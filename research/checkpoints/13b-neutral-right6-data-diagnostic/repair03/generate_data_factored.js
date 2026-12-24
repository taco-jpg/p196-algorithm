function buildRight6FactoredData(original) {
  const marker="def roots : List (List Nat) := ";
  const start=original.indexOf(marker), end=original.indexOf("\n\ntheorem roots_generated",start);
  if(start<0||end<0||original.indexOf(marker,start+1)>=0) throw Error("original declaration anchors");
  const prefix=original.slice(0,start), literal=original.slice(start+marker.length,end);
  const rows=JSON.parse(literal);
  if(rows.length!==15610||rows.some(r=>r.length!==6||r.some(x=>!Number.isSafeInteger(x)||x<0))) throw Error("original literal shape");
  const rowTexts=literal.match(/\[(?:\d+,){5}\d+\]/g);
  if(rowTexts.length!==rows.length) throw Error("literal token count");
  const groups=Array.from({length:19},()=>Array.from({length:19},()=>[]));
  for(let i=0;i<rows.length;i++){const r=rows[i];if(r[0]>=19||r[1]>=19)throw Error("prefix bounds");groups[r[0]][r[1]].push(i);}
  const indices=groups.flat(2);
  if(indices.length!==rows.length||indices.some((x,i)=>x!==i))throw Error("frozen order changed");
  const pad=n=>String(n).padStart(2,"0"), root="lean/P196/NeutralNineRightWidthSix/", files={};
  const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 16000000\n";
  const range19="["+Array.from({length:19},(_,i)=>i).join(",")+"]";
  const range488="["+Array.from({length:488},(_,i)=>i).join(",")+"]";
  let support=prefix.replace("import P196.NeutralNineRightFiniteSearch.Core\n",
    "import P196.NeutralNineRightFiniteSearch.Core\nimport Init.Data.List.Nat.TakeDrop\nimport Init.Data.List.Range\n");
  support+=`namespace DataRep

/- The candidate predicate and candidate ordering above are unchanged.
Only the proof of their equality to the saved literal is factored. -/
def candidatePair (a b : Nat) : List (List Nat) :=
  (List.range 19).flatMap fun c =>
    (List.range 19).flatMap fun d =>
      [1,10].map fun x => [a,b,c,d,x,4]

def generatedPair (a b : Nat) : List (List Nat) :=
  (candidatePair a b).filter rootAllowed

def generatedFirst (a : Nat) : List (List Nat) :=
  (List.range 19).flatMap (generatedPair a)

theorem generatedRoots_decompose :
    generatedRoots = (List.range 19).flatMap generatedFirst := by
  simp only [generatedRoots, candidates, generatedFirst, generatedPair,
    candidatePair, List.filter_flatMap]

theorem range19_eq : List.range 19 = ${range19} := by rfl

theorem range488_eq : List.range 488 = ${range488} := by rfl

universe u

theorem flatMap_blocks_eq_take {α : Type u} (xs : List α) (k n : Nat) :
    (List.range n).flatMap (fun i => (xs.drop (k*i)).take k) =
      xs.take (k*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
    simpa only [Nat.mul_succ] using
      (List.take_add (l := xs) (i := k*n) (j := k)).symm

theorem partition_of_length_le {α : Type u} (xs : List α) (k n : Nat)
    (h : xs.length ≤ k*n) :
    xs = (List.range n).flatMap (fun i => (xs.drop (k*i)).take k) := by
  rw [flatMap_blocks_eq_take]
  exact (List.take_of_length_le h).symm

end DataRep

#print axioms generated_mem
#print axioms DataRep.generatedRoots_decompose
#print axioms DataRep.flatMap_blocks_eq_take
#print axioms DataRep.partition_of_length_le
end NeutralNineRightWidthSix
`;
  files[root+"DataSupport.lean"]=support;
  const firsts=[], firstEqs=[], firstLengths=[], stats=[];
  for(let a=0;a<19;a++) {
    const aa=pad(a), ns="DataRep.A"+aa, base="DataLiteral"+aa, blockNames=[];
    let literals=`import P196.NeutralNineRightWidthSix.DataSupport\n\nnamespace NeutralNineRightWidthSix.${ns}\n\n${options}\n`;
    let proofs=`import P196.NeutralNineRightWidthSix.${base}\n\nnamespace NeutralNineRightWidthSix.${ns}\n\n${options}\n`;
    for(let b=0;b<19;b++){
      const bb=pad(b), name="block"+bb, ids=groups[a][b];
      blockNames.push(name);
      literals+=`def ${name} : List (List Nat) := [\n${ids.map(i=>"  "+rowTexts[i]).join(",\n")}\n]\n\n`;
      literals+=`theorem ${name}_length : ${name}.length = ${ids.length} := by rfl\n\n`;
      proofs+=`theorem ${name}_generated : ${name} = generatedPair ${a} ${b} := by\n  decide +kernel\n\n`;
      stats.push({a,b,length:ids.length,first_original_index:ids[0],last_original_index:ids.at(-1)});
    }
    const n=groups[a].reduce((s,g)=>s+g.length,0);
    literals+=`def rows : List (List Nat) :=\n  ${blockNames.join(" ++ ")}\n\n`;
    literals+=`theorem rows_length : rows.length = ${n} := by\n  simp only [rows, List.length_append,\n    ${blockNames.map(x=>x+"_length").join(", ")}]\n\n`;
    literals+=`end NeutralNineRightWidthSix.${ns}\n\n#print axioms NeutralNineRightWidthSix.${ns}.rows_length\n`;
    proofs+=`theorem rows_generated : rows = generatedFirst ${a} := by\n  simp only [rows, ${blockNames.map(x=>x+"_generated").join(", ")},\n    generatedFirst, range19_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil]\n\n`;
    proofs+=`end NeutralNineRightWidthSix.${ns}\n\n#print axioms NeutralNineRightWidthSix.${ns}.rows_generated\n`;
    files[root+base+".lean"]=literals;
    files[root+"DataGenerated"+aa+".lean"]=proofs;
    firsts.push(ns+".rows");firstEqs.push(ns+".rows_generated");firstLengths.push(ns+".rows_length");
  }
  const partitionStart=original.indexOf("theorem roots_partition :");
  const partitionProof=original.indexOf(" := by\n",partitionStart);
  if(partitionStart<0||partitionProof<0)throw Error("partition declaration");
  const partitionStatement=original.slice(partitionStart,partitionProof);
  let data=Array.from({length:19},(_,a)=>"import P196.NeutralNineRightWidthSix.DataGenerated"+pad(a)).join("\n")+"\n\n";
  data+=`namespace NeutralNineRightWidthSix\n\n${options}\n`;
  data+=`/- Exact original literal order, through 361 bounded prefix groups.\nNo candidate search is performed by the source generator. -/\ndef roots : List (List Nat) :=\n  ${firsts.join(" ++ ")}\n\n`;
  data+=`theorem roots_generated : roots=generatedRoots := by\n  rw [DataRep.generatedRoots_decompose]\n  simp only [roots, ${firstEqs.join(", ")},\n    DataRep.range19_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil]\n\n`;
  data+=`theorem roots_length : roots.length = 15610 := by\n  simp only [roots, List.length_append,\n    ${firstLengths.join(", ")}]\n\n`;
  data+="def chunk (i : Nat) : List (List Nat) := (roots.drop (32*i)).take 32\n\n";
  data+=partitionStatement+` := by
  have hlen : roots.length ≤ 32*488 := by
    rw [roots_length]
    decide
  have h := DataRep.partition_of_length_le roots 32 488 hlen
  change roots = (List.range 488).flatMap chunk at h
  simpa only [DataRep.range488_eq, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] using h

#print axioms generated_mem
#print axioms roots_generated
#print axioms roots_length
#print axioms roots_partition
end NeutralNineRightWidthSix
`;
  files[root+"Data.lean"]=data;
  return {files,stats,rows,rowTexts,literal,originalPrefix:prefix,partitionStatement,
    originalPredicateBlock:prefix.slice(prefix.indexOf("def rootAllowed")),
    options,moduleCount:Object.keys(files).length,candidateCasesPerPair:19*19*2};
}
