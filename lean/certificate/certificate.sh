#!/bin/sh
# Checks the library with two programs and writes certificate.txt and boundary.ndjson.xz.
# In the folder lean, after `lake build`:  sh certificate/certificate.sh OUTPUT_FOLDER
# It needs git, xz, and cargo, the build program of Rust.
set -eu
out=$(mkdir -p "$1" && cd "$1" && pwd)
tools=$out/tools
libraries="Boundary Reconstruction Answers Rankings Geometry Examples Shared Canon"
exporter=15f6055e299ad5b89345e533cc2192f4cc00f659   # github.com/leanprover/lean4export, v4.33.0
checker=7aa17cf6d5aca6a298db935f5a317076db2d1e25    # github.com/ammkrn/nanoda_lib, 0.4.33

# The sources are those of the commit, and every file has been built.
sources() { git ls-files "$@" '*.lean' lakefile.toml lake-manifest.json lean-toolchain; }
if [ -n "$(sources --modified)$(git ls-files --others --exclude-standard '*.lean')" ]; then
  echo "the sources differ from the commit"; exit 1
fi
files=$(git ls-files '*.lean')
for file in $files; do
  [ -f ".lake/build/lib/lean/${file%.lean}.olean" ] || { echo "not built: $file"; exit 1; }
done

# 1. Lean's own checker puts every declaration of every file through the kernel once more.
#    One thread, because each one loads all of Mathlib that a file needs.
for library in $libraries; do
  LEAN_NUM_THREADS=1 lake env "$(lean --print-prefix)/bin/leanchecker" "$library"
done

# 2. The exporter writes the proofs to a file, and a checker that shares no code with Lean reads it.
fetch() {
  [ -d "$tools/$2" ] || git clone -q "https://github.com/$1/$2" "$tools/$2"
  git -C "$tools/$2" checkout -q "$3"
}
fetch leanprover lean4export "$exporter"
fetch ammkrn nanoda_lib "$checker"
cp lean-toolchain "$tools/lean4export/"
(cd "$tools/lean4export" && lake build -q)
(cd "$tools/nanoda_lib" && cargo build -q --release --locked)

verify() {  # NAME, then the arguments of the exporter; prints the number of declarations
  name=$1; shift
  lake env "$tools/lean4export/.lake/build/bin/lean4export" "$@" > "$out/$name.ndjson"
  cat > "$out/$name.json" <<END
{ "export_file_path": "$out/$name.ndjson", "use_stdin": false, "num_threads": 2, "stack_size_bytes": 1073741824,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
  "nat_extension": true, "string_extension": true, "pp_to_stdout": true, "print_success_message": true }
END
  "$tools/nanoda_lib/target/release/nanoda_bin" "$out/$name.json" > "$out/$name.txt"
  sed -n 's/^Checked \([0-9]*\) declarations with no errors$/\1/p' "$out/$name.txt" | grep .
}
names=$(grep -rh '^#print axioms' --include='*.lean' $libraries Boundary.lean 2>/dev/null | cut -d' ' -f3 | sort -u)
modules=$(grep -rl '^#print axioms' --include='*.lean' $libraries Boundary.lean 2>/dev/null | sed 's/\.lean$//; s,/,.,g' | sort -u)
theorem=$(verify boundary Boundary -- boundary)
results=$(verify results $modules -- $names)
rm "$out/results.ndjson"

# 3. The certificate.
sum() { sha256sum | cut -d' ' -f1; }
cat > "$out/certificate.txt" <<END
THE CHAIN LAW: CERTIFICATE FOR THE LIBRARY IN LEAN

What was checked
  repository   https://github.com/ajhewitt/chain-law
  commit       $(git rev-parse HEAD)
  sources      $(sources -s | sum)
               To compare, run this in the folder lean:
               git ls-files -s '*.lean' lakefile.toml lake-manifest.json lean-toolchain | sha256sum
  Lean         $(sed 's/.*://' lean-toolchain)
  Mathlib      $(tr -d '\n' < lake-manifest.json | grep -o '{[^{}]*mathlib4"[^{}]*}' | sed 's/.*"rev": *"\([^"]*\)".*/\1/')
  where        ${RUN:-a machine of the person who ran the script}

What came out
  1. Lean has built every file of the library, $(echo "$files" | wc -l) in all.
  2. leanchecker, a program that comes with Lean, has put every declaration of every file through
     Lean's kernel once more.
  3. nanoda, a checker in Rust that shares no code with Lean, has verified the theorem \`boundary\`
     with everything it rests on, Mathlib included: $theorem declarations, no errors.
  4. nanoda has done the same for all $(echo "$names" | wc -l) named results of the library: $results declarations, no errors.
  Three axioms were allowed in 3 and 4, those of Lean's own logic: propext, Classical.choice and
  Quot.sound. Any other axiom, or a gap in a proof, would have ended the check with an error.

What this does not say
  Whether the statements mean what the pages say they mean. No program can know this. The theorem
  with its definitions takes about 95 lines, in Reconstruction/Premises.lean, Results.lean and
  Limits.lean. They are for you to read.

The proof itself
  boundary.ndjson   SHA-256 $(sum < "$out/boundary.ndjson")
  This file holds the theorem and its whole proof. It lies beside the release, packed as
  boundary.ndjson.xz. nanoda checks it in less than a minute, without Lean and without Mathlib.
  The parts taken from Mathlib are under the Apache License 2.0.
END
xz -T0 -6 -f "$out/boundary.ndjson"
cat "$out/certificate.txt"
