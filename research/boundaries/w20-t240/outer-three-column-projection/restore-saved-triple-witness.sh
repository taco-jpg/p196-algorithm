checkpoint=research/boundaries/w20-t240/outer-three-column-projection
scratch=$(mktemp -d)
cp -R "$checkpoint" "$scratch/checkpoint"
cd "$scratch/checkpoint"
for source in P196/W20ScalarT240/Spec.lean P196/W20ScalarT240/TripleWitness.lean P196/W20ScalarT240/TripleInterface.lean ImportProbe.lean; do
  cp "$source.txt" "$source"
done
python3 export_lean.py
printf 'Original-layout scratch directory: %s\n' "$PWD"
