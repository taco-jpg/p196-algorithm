function generateMixedDepthFourRootSources(data) {
  const stem="Terminal22PersistentTwoColumnFourCut";
  const ns="W20ScalarT240."+stem;
  const mod="P196.W20ScalarT240."+stem;
  const prior="P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumn";
  const priorNS="Terminal22TenOneFiveEighteenColumn";
  const oldNS="Terminal22TenOneEightEighteenNextColumn";
  const files=[], phases=[], parts=[], groups=[];
  const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i]!==b[i])return a[i]-b[i];}return a.length-b.length;};
  const row=q=>"["+q.join(",")+"]";
  const rows=qs=>"["+qs.map(row).join(",\n  ")+"]";
  const sortRows=level=>level.nodes.map(n=>n.row.slice()).sort(cmp);
  const pad=n=>String(n).padStart(3,"0");
  function tree(qs) {
    if(qs.length===0)return ".empty";
    const m=Math.floor(qs.length/2);
    return "(.node "+tree(qs.slice(0,m))+" "+row(qs[m])+" "+tree(qs.slice(m+1))+")";
  }
  function tuple(xs){return xs.length===1?xs[0]:"⟨"+xs.join(", " )+"⟩";}
  function pre(imports){
    return imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+
      "\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest"+
      "\nopen PrefixTreeMixedDepth\nset_option autoImplicit false\nset_option Elab.async false"+
      "\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";
  }
  function add(suffix,imports,body,kind,phase=null){
    const module=mod+suffix;
    const text=pre(imports)+body+"\nend "+ns+"\n";
    files.push({module,path:"source/"+module.replaceAll(".","/")+".lean.txt",
      suffix,kind,phase,imports,prior_status:"NOT_INVOKED",text});
  }
  function print(n){return "#print axioms "+n+"\n";}
  const oneMap=new Map(data.one_levels.map(x=>[x.phase,x]));
  const twoMap=new Map(data.two_levels.map(x=>[x.phase,x]));
  if(data.seeds.length!==4||data.first_combined_empty_phase!==53)throw Error("unexpected boundary");
  add("Guards",["P196.W20ScalarT240.PrefixTreeMixedDepth",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnGuards"],
    "def oneGuard (s : Nat) (q : List Nat) : Bool :=\n  "+oldNS+".extendedGuard s q\n","guard");
  for(let s=22;s<=53;s++){
    const a=sortRows(oneMap.get(s)), b=sortRows(twoMap.get(s));
    for(const qs of [a,b]){
      if(qs.length&&qs.some(q=>q.length!==qs[0].length||q.some(x=>!Number.isInteger(x)||x<0||x>18)))throw Error("invalid row");
      for(let i=1;i<qs.length;i++)if(cmp(qs[i-1],qs[i])>=0)throw Error("duplicate row");
    }
    const imports=[mod+"Guards"];
    if(s<=45)imports.push(prior+"Trees");
    const previous=s<=45?priorNS+".fTree"+s:".leaf .empty";
    const body="def aTree"+s+" : PrefixTree :=\n  "+tree(a)+"\n\n"+
      "def aAt"+s+" : List (List Nat) := members aTree"+s+"\n\n"+
      "def priorTree"+s+" : Forest := "+previous+"\n\n"+
      "def priorAt"+s+" : List (List Nat) := forestMembers priorTree"+s+"\n\n"+
      "def oneTree"+s+" : Forest := .join priorTree"+s+" (.leaf aTree"+s+")\n\n"+
      "def oneAt"+s+" : List (List Nat) := forestMembers oneTree"+s+"\n\n"+
      "def twoTree"+s+" : PrefixTree :=\n  "+tree(b)+"\n\n"+
      "def twoAt"+s+" : List (List Nat) := members twoTree"+s+"\n";
    add("Tree"+s,imports,body,"phase_tree",s);
    phases.push({phase:s,one_rows:a,two_rows:b,one_count:a.length,two_count:b.length});
  }
  function claim(kind,s,src){
    return kind==="one"?"forestStepClaim "+s+" "+src+" oneTree"+(s+1)+" (oneGuard "+(s+1)+")":
      "projectedTreeStepClaim "+s+" "+src+" oneTree"+(s+1)+" twoTree"+(s+1)+" (oneGuard "+(s+1)+")";
  }
  function makeGroups(kind,s,qs){
    const chunks=[];for(let i=0;i<qs.length;i+=32)chunks.push(qs.slice(i,i+32));
    const phaseGroups=[];
    for(let gi=0;gi<Math.ceil(chunks.length/8);gi++){
      const chunkRecords=[];let body="";
      for(let ci=gi*8;ci<Math.min((gi+1)*8,chunks.length);ci++){
        const src=kind+"Rows"+s+"_"+pad(ci), thm=kind+"Part"+s+"_"+pad(ci);
        body+="def "+src+" : List (List Nat) :=\n  "+rows(chunks[ci])+"\n\n"+
          "theorem "+thm+" :\n    "+claim(kind,s,src)+" := by\n"+
          "  unfold "+(kind==="one"?"forestStepClaim":"projectedTreeStepClaim")+"\n"+
          "  decide +kernel\n\n"+print(thm)+"\n";
        const r={kind,phase:s,part:ci,source:src,theorem:thm,rows:chunks[ci]};
        parts.push(r);chunkRecords.push(r);
      }
      const src=kind+"GroupRows"+s+"_"+pad(gi), thm=kind+"GroupStep"+s+"_"+pad(gi);
      body+="def "+src+" : List (List Nat) :=\n  "+chunkRecords.map(x=>x.source).join(" ++ ")+"\n\n"+
        "theorem "+thm+" :\n    "+claim(kind,s,src)+" := by\n  intro c\n";
      if(chunkRecords.length===1)body+="  exact "+chunkRecords[0].theorem+" c\n";
      else body+="  simp only ["+src+", List.all_append, Bool.and_eq_true]\n  exact "+
        tuple(chunkRecords.map(x=>x.theorem+" c"))+"\n";
      body+="\n"+print(thm);
      const suffix=(kind==="one"?"One":"Two")+"Group"+s+"_"+pad(gi);
      add(suffix,[mod+"Tree"+(s+1)],body,kind+"_group",s);
      const g={kind,phase:s,group:gi,source:src,theorem:thm,module:mod+suffix,
        chunks:chunkRecords.map(x=>x.part),rows:chunkRecords.flatMap(x=>x.rows)};
      groups.push(g);phaseGroups.push(g);
    }
    return phaseGroups;
  }
  for(const p of phases.filter(p=>p.phase<=52)){
    makeGroups("one",p.phase,p.one_rows);
    makeGroups("two",p.phase,p.two_rows);
  }
  for(let s=22;s<=52;s++){
    const gs=groups.filter(x=>x.phase===s&&x.kind==="one");
    const ts=groups.filter(x=>x.phase===s&&x.kind==="two");
    const imports=[mod+"Tree"+s,mod+"Tree"+(s+1),...gs.map(x=>x.module),...ts.map(x=>x.module)];
    if(s<=44)imports.push(prior+"Finite");
    let body="theorem onePartition"+s+" : aAt"+s+" =\n    "+gs.map(x=>x.source).join(" ++ ")+
      " := by\n  decide +kernel\n\n"+
      "theorem aStep"+s+" :\n    "+claim("one",s,"aAt"+s)+" := by\n"+
      "  intro c\n  rewrite [onePartition"+s+"]\n";
    if(gs.length===1)body+="  exact "+gs[0].theorem+" c\n";
    else body+="  simp only [List.all_append, Bool.and_eq_true]\n  exact "+
      tuple(gs.map(x=>x.theorem+" c"))+"\n";
    body+="\ntheorem oneStep"+s+" :\n    "+claim("one",s,"oneAt"+s)+" := by\n"+
      "  have hprior : "+claim("one",s,"priorAt"+s)+" := by\n";
    if(s<=44){
      body+="    change forestStepClaim "+s+" "+priorNS+".fAt"+s+
        " (.join "+priorNS+".fTree"+(s+1)+" (.leaf aTree"+(s+1)+")) ("+oldNS+".extendedGuard "+(s+1)+")\n"+
        "    exact extend_right "+s+" "+priorNS+".fAt"+s+" "+priorNS+".fTree"+(s+1)+
        " (.leaf aTree"+(s+1)+") ("+oldNS+".extendedGuard "+(s+1)+") "+priorNS+".step"+s+"\n";
    }else body+="    intro c\n    rfl\n";
    body+="  exact append_sources "+s+" priorAt"+s+" aAt"+s+" oneTree"+(s+1)+
      " (oneGuard "+(s+1)+") hprior aStep"+s+"\n\n";
    if(ts.length){
      body+="theorem twoPartition"+s+" : twoAt"+s+" =\n    "+ts.map(x=>x.source).join(" ++ ")+
        " := by\n  decide +kernel\n\n"+
        "theorem twoStep"+s+" :\n    "+claim("two",s,"twoAt"+s)+" := by\n"+
        "  intro c\n  rewrite [twoPartition"+s+"]\n";
      if(ts.length===1)body+="  exact "+ts[0].theorem+" c\n";
      else body+="  simp only [List.all_append, Bool.and_eq_true]\n  exact "+
        tuple(ts.map(x=>x.theorem+" c"))+"\n";
    }else body+="theorem twoStep"+s+" :\n    "+claim("two",s,"twoAt"+s)+
      " := by\n  intro c\n  rfl\n";
    body+="\n"+print("onePartition"+s)+print("aStep"+s)+print("oneStep"+s);
    if(ts.length)body+=print("twoPartition"+s);
    body+=print("twoStep"+s);
    add("Step"+s,imports,body,"phase_step",s);
  }
  let seedBody="def seed (i : Fin 4) : List Nat :=\n  ("+rows(data.seeds.map(x=>x.row))+
    " : List (List Nat)).getD i.val []\n\n"+
    "def base (j : Fin 3) : Nat := ([0,80,160] : List Nat).getD j.val 0\n\n"+
    "theorem seed_pair_cover : ∀ i : Fin 4, ∀ x y : Fin 19,\n"+
    "    (forestContains (seed i ++ [x.val]) oneTree22 ||\n"+
    "      contains (seed i ++ [x.val,y.val]) twoTree22)=true := by\n"+
    "  decide +kernel\n\n"+
    "theorem scalar_extension_cover : ∀ i : Fin 4, ∀ j : Fin 3,\n"+
    "    forestContains (seed i ++ [scalar (base j+22)]) oneTree22=true ∨\n"+
    "      (i.val=0 ∧ j.val=1) := by\n  decide +kernel\n\n"+
    "theorem seed_tail_nonscalar : ∀ i : Fin 4, ∀ j : Fin 3,\n"+
    "    (seed i).getD 11 0 ≠ scalar (base j+22) := by\n  decide +kernel\n\n"+
    "theorem exceptional_width13_step : ∀ c : Fin 2,\n"+
    "    (partialRaw 22 (seed ⟨0,by decide⟩ ++ [8]) c.val).getD 12 0=10 := by\n"+
    "  decide +kernel\n\n";
  for(const n of ["seed_pair_cover","scalar_extension_cover","seed_tail_nonscalar","exceptional_width13_step"])seedBody+=print(n);
  add("Seeds",[mod+"Tree22"],seedBody,"seed");
  add("Finite",[mod+"Seeds",...Array.from({length:31},(_,i)=>mod+"Step"+(i+22))],
    "theorem emptyOne53 : oneAt53=[] := by\n  rfl\n\n"+
    "theorem emptyTwo53 : twoAt53=[] := by\n  rfl\n\n"+
    print("emptyOne53")+print("emptyTwo53"),"aggregate");
  return {schema:"p196-mixed-depth-four-root-generated-sources-v1",files,phases,parts,groups,
    build_order:files.map(x=>x.module),status:"NOT_INVOKED",transition_model_calls:0,
    selector_calls:0,kernel_invocations:0};
}