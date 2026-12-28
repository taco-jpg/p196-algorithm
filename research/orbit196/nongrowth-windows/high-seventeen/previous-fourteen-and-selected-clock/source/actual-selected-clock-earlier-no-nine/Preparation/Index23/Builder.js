return function build(I){
  if(I.schema!=="direct196-index23-transport-input-v1") throw Error("input schema");
  const required=[
    "have hMK : ∀ i, i<N+1 → nextColumns (columnSum m N) N i=(columnSum k K) i",
    "have hKJ : ∀ i, i<N+1 → nextColumns (columnSum k K) (N+1) i=(columnSum j J) i"
  ];
  for(const s of required) if(!I.context.exactSetup.includes(s)) throw Error("literal map declaration absent");
  if(I.fragment!=="  have hNextRoom : 22+1<N := by omega\n  have hNextMaps :\n      nextColumns mm N (22+1)=kk (22+1) ∧\n      nextColumns kk (N+1) (22+1)=jj (22+1) :=\n    ⟨hMK 23 (by omega),hKJ 23 (by omega)⟩\n") throw Error("fragment drift");
  const source="-- Source fragment for the existing actual24 scope.\n-- Not a new public theorem; no Lean compilation is claimed.\n-- Parent "+I.parent.source.git_blob+" remains unchanged.\n"+I.fragment;
  const ledger=JSON.stringify({
    schema:"direct196-index23-transport-ledger-v1",status:I.status,
    parent:I.parent,context:I.context,bindings:I.bindings,
    integerCertificates:[
      {premises:["27≤N"],conclusion:"22+1<N",constantSlack:3},
      {premises:["27≤N"],conclusion:"23<N+1",constantSlack:4}
    ],
    proofUses:{canonicalPointMaps:2,explicitMapOperands:4,additionalOriginalCallers:0},
    constraints:I.constraints
  },null,2)+"\n";
  return {source,ledger};
};