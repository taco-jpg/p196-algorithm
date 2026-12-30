"use strict";
function generateThreeDepthFourRootSources(data) {
 const stem="Terminal22PersistentThreeColumnFourCut",ns="W20ScalarT240."+stem,mod="P196.W20ScalarT240."+stem;
 const old="Terminal22PersistentTwoColumnFourCut",oldMod="P196.W20ScalarT240."+old;
 const files=[],phases=[],parts=[],groups=[],seedCases=[];
 const ck=(p,m)=>{if(!p)throw Error("SOURCE_GENERATION_BOUNDARY: "+m);};
 const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const row=q=>"["+q.join(",")+"]",rows=qs=>"["+qs.map(row).join(",\n  ")+"]",pad=n=>String(n).padStart(3,"0");
 const tuple=xs=>xs.length===1?xs[0]:"⟨"+xs.join(", ")+"⟩";
 function tree(qs){if(!qs.length)return ".empty";const m=Math.floor(qs.length/2);return"(.node "+tree(qs.slice(0,m))+" "+row(qs[m])+" "+tree(qs.slice(m+1))+")";}
 function pre(imports){return imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\nopen PrefixTreeMixedDepth PrefixTreeThreeDepth\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";}
 function add(suffix,imports,body,kind,phase=null){const module=mod+suffix,text=pre(imports)+body+"\nend "+ns+"\n";files.push({module,path:"source/"+module.replaceAll(".","/")+".lean.txt",suffix,kind,phase,imports,prior_status:"NOT_INVOKED",text});}
 const print=n=>"#print axioms "+n+"\n";
 ck(data.status==="SAVED_NEGATIVE_DAG_EXTRACTED_FINITE_LEAN_OBLIGATIONS_NOT_INVOKED"&&data.seeds.length===4&&data.final_phase===53,"exact extraction scope");
 ck(data.counts.initial_triples===27075&&data.counts.omitted_C_first_zero===361,"only C first-zero omitted");
 ck(JSON.stringify(data.seeds.map(s=>s.parameter))===JSON.stringify([[6,0,0,1],[6,0,0,10],[6,0,5,4],[14,1,0,0]]),"A/B/C/D seed order");
 const levelMaps=[data.one_levels,data.two_levels,data.three_levels].map(ls=>new Map(ls.map(l=>[l.phase,l])));
 ck(levelMaps.every(m=>m.size===32),"all32 source phases");
 add("Guards",["P196.W20ScalarT240.PrefixTreeThreeDepth",oldMod+"Guards"],"def oneGuard (s : Nat) (q : List Nat) : Bool :=\n  "+old+".oneGuard s q\n","guard");
 for(let s=22;s<=53;s++){
  const qs=levelMaps.map((m,li)=>{const l=m.get(s);ck(l&&l.phase===s,"phase present");const a=l.nodes.map(n=>n.row.slice()).sort(cmp),depth=12-(Math.floor((s-1)/4)-5)+li+1;
   ck(a.every(q=>q.length===depth&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)),"natural layer depth and bounds");for(let i=1;i<a.length;i++)ck(cmp(a[i-1],a[i])<0,"unique source rows");return a;});
  const [a,b,c]=qs;
  const body="def aTree"+s+" : PrefixTree :=\n  "+tree(a)+"\n\n"+
   "def aAt"+s+" : List (List Nat) := members aTree"+s+"\n\n"+
   "def bTree"+s+" : PrefixTree :=\n  "+tree(b)+"\n\n"+
   "def bAt"+s+" : List (List Nat) := members bTree"+s+"\n\n"+
   "def oneTree"+s+" : Forest := .join "+old+".oneTree"+s+" (.leaf aTree"+s+")\n\n"+
   "def oneAt"+s+" : List (List Nat) := forestMembers oneTree"+s+"\n\n"+
   "def twoTree"+s+" : Forest := .join (.leaf "+old+".twoTree"+s+") (.leaf bTree"+s+")\n\n"+
   "def twoAt"+s+" : List (List Nat) := forestMembers twoTree"+s+"\n\n"+
   "def threeTree"+s+" : PrefixTree :=\n  "+tree(c)+"\n\n"+
   "def threeAt"+s+" : List (List Nat) := members threeTree"+s+"\n";
  add("Tree"+s,[mod+"Guards",oldMod+"Tree"+s],body,"phase_tree",s);
  phases.push({phase:s,one_rows:a,two_rows:b,three_rows:c,one_count:a.length,two_count:b.length,three_count:c.length});
 }
 function claim(kind,s,src){return(kind==="one"?"forestStepClaim":kind==="two"?"projectedForestStepClaim":"tripleTreeStepClaim")+" "+s+" "+src+" oneTree"+(s+1)+(kind==="one"?"":" twoTree"+(s+1))+(kind==="three"?" threeTree"+(s+1):"")+" (oneGuard "+(s+1)+")";}
 function makeGroups(kind,s,qs){const chunks=[];for(let i=0;i<qs.length;i+=32)chunks.push(qs.slice(i,i+32));
  for(let gi=0;gi<Math.ceil(chunks.length/8);gi++){let body="";const cs=[];
   for(let ci=gi*8;ci<Math.min((gi+1)*8,chunks.length);ci++){
    const src=kind+"Rows"+s+"_"+pad(ci),thm=kind+"Part"+s+"_"+pad(ci);
    body+="def "+src+" : List (List Nat) :=\n  "+rows(chunks[ci])+"\n\n"+"theorem "+thm+" :\n    "+claim(kind,s,src)+" := by\n  unfold "+(kind==="one"?"forestStepClaim":kind==="two"?"projectedForestStepClaim":"tripleTreeStepClaim")+"\n  decide +kernel\n\n"+print(thm)+"\n";
    const r={kind,phase:s,part:ci,source:src,theorem:thm,rows:chunks[ci]};parts.push(r);cs.push(r);
   }
   const src=kind+"GroupRows"+s+"_"+pad(gi),thm=kind+"GroupStep"+s+"_"+pad(gi);
   body+="def "+src+" : List (List Nat) :=\n  "+cs.map(x=>x.source).join(" ++ ")+"\n\n"+"theorem "+thm+" :\n    "+claim(kind,s,src)+" := by\n  intro c\n";
   if(cs.length===1)body+="  exact "+cs[0].theorem+" c\n";
   else body+="  simp only ["+src+", List.all_append, Bool.and_eq_true]\n  exact "+tuple(cs.map(x=>x.theorem+" c"))+"\n";
   body+="\n"+print(thm);
   const suffix=kind[0].toUpperCase()+kind.slice(1)+"Group"+s+"_"+pad(gi);
   add(suffix,[mod+"Tree"+(s+1)],body,kind+"_group",s);
   groups.push({kind,phase:s,group:gi,source:src,theorem:thm,module:mod+suffix,chunks:cs.map(x=>x.part),rows:cs.flatMap(x=>x.rows)});
  }
 }
 for(const p of phases.filter(p=>p.phase<=52))for(const kind of["one","two","three"])makeGroups(kind,p.phase,p[kind+"_rows"]);
 for(let s=22;s<=52;s++){
  const pg=groups.filter(g=>g.phase===s),imports=[mod+"Tree"+s,mod+"Tree"+(s+1),oldMod+"Step"+s,...pg.map(g=>g.module)];
  let body="";
  for(const kind of["one","two","three"]){
   const gs=pg.filter(g=>g.kind===kind),prefix=kind==="one"?"a":kind==="two"?"b":"three";
   const src=prefix+"At"+s,partition=prefix+"Partition"+s,step=prefix+"Step"+s;
   body+="theorem "+partition+" : "+src+" =\n    "+(gs.length?gs.map(g=>g.source).join(" ++ "):"[]")+" := by\n  "+(gs.length?"decide +kernel":"rfl")+"\n\n";
   body+="theorem "+step+" :\n    "+claim(kind,s,src)+" := by\n  intro c\n";
   if(!gs.length)body+="  rfl\n";
   else{
    body+="  rewrite ["+partition+"]\n";
    if(gs.length===1)body+="  exact "+gs[0].theorem+" c\n";
    else body+="  simp only [List.all_append, Bool.and_eq_true]\n  exact "+tuple(gs.map(g=>g.theorem+" c"))+"\n";
   }
   body+="\n"+print(partition)+print(step)+"\n";
  }
  body+="theorem oneStep"+s+" :\n    "+claim("one",s,"oneAt"+s)+" := by\n"+
   "  have hprior : forestStepClaim "+s+" "+old+".oneAt"+s+" oneTree"+(s+1)+" (oneGuard "+(s+1)+") := by\n"+
   "    change forestStepClaim "+s+" "+old+".oneAt"+s+" (.join "+old+".oneTree"+(s+1)+" (.leaf aTree"+(s+1)+")) ("+old+".oneGuard "+(s+1)+")\n"+
   "    exact PrefixTreeForest.extend_right "+s+" "+old+".oneAt"+s+" "+old+".oneTree"+(s+1)+" (.leaf aTree"+(s+1)+") ("+old+".oneGuard "+(s+1)+") "+old+".oneStep"+s+"\n"+
   "  change forestStepClaim "+s+" ("+old+".oneAt"+s+" ++ aAt"+s+") oneTree"+(s+1)+" (oneGuard "+(s+1)+")\n"+
   "  exact PrefixTreeForest.append_sources "+s+" "+old+".oneAt"+s+" aAt"+s+" oneTree"+(s+1)+" (oneGuard "+(s+1)+") hprior aStep"+s+"\n\n";
  body+="theorem twoStep"+s+" :\n    "+claim("two",s,"twoAt"+s)+" := by\n"+
   "  have hprior : projectedForestStepClaim "+s+" "+old+".twoAt"+s+" oneTree"+(s+1)+" twoTree"+(s+1)+" (oneGuard "+(s+1)+") := by\n"+
   "    change projectedForestStepClaim "+s+" "+old+".twoAt"+s+" (.join "+old+".oneTree"+(s+1)+" (.leaf aTree"+(s+1)+")) (.join (.leaf "+old+".twoTree"+(s+1)+") (.leaf bTree"+(s+1)+")) ("+old+".oneGuard "+(s+1)+")\n"+
   "    have h0 := from_projected_tree_step "+s+" "+old+".twoAt"+s+" "+old+".oneTree"+(s+1)+" "+old+".twoTree"+(s+1)+" ("+old+".oneGuard "+(s+1)+") "+old+".twoStep"+s+"\n"+
   "    exact extend_projected_forests "+s+" "+old+".twoAt"+s+" "+old+".oneTree"+(s+1)+" (.leaf "+old+".twoTree"+(s+1)+") (.leaf aTree"+(s+1)+") (.leaf bTree"+(s+1)+") ("+old+".oneGuard "+(s+1)+") h0\n"+
   "  change projectedForestStepClaim "+s+" ("+old+".twoAt"+s+" ++ bAt"+s+") oneTree"+(s+1)+" twoTree"+(s+1)+" (oneGuard "+(s+1)+")\n"+
   "  exact append_projected_sources "+s+" "+old+".twoAt"+s+" bAt"+s+" oneTree"+(s+1)+" twoTree"+(s+1)+" (oneGuard "+(s+1)+") hprior bStep"+s+"\n\n";
  body+=print("oneStep"+s)+print("twoStep"+s);
  add("Step"+s,imports,body,"phase_step",s);
 }
 add("SeedDefs",[mod+"Tree22"],"def seed (i : Fin 4) : List Nat :=\n  ("+rows(data.seeds.map(s=>s.row))+" : List (List Nat)).getD i.val []\n","seed_definition");
 function seedClaim(i,x){return"(forestContains (seed "+i+" ++ ["+x+"]) oneTree22 ||\n      (forestContains (seed "+i+" ++ ["+x+",y.val]) twoTree22 ||\n        contains (seed "+i+" ++ ["+x+",y.val,z.val]) threeTree22))=true";}
 const casePairs=[];for(let i=0;i<4;i++)for(let x=0;x<19;x++)if(!(i===2&&x===0))casePairs.push([i,x]);
 for(let gi=0;gi<Math.ceil(casePairs.length/8);gi++){
  let body="";for(const[i,x]of casePairs.slice(gi*8,(gi+1)*8)){
   const name="seedCase"+i+"_"+pad(x),statement="theorem "+name+" : ∀ y z : Fin 19,\n    "+seedClaim("⟨"+i+",by decide⟩",String(x));
   body+=statement+" := by\n  decide +kernel\n\n"+print(name)+"\n";
   seedCases.push({i,x,theorem:name,module:mod+"SeedCases"+pad(gi),closed_cases:361});
  }
  add("SeedCases"+pad(gi),[mod+"SeedDefs"],body,"seed_cases");
 }
 let seeds="theorem seed_triple_cover (i : Fin 4) (x y z : Fin 19)\n    (hc : i.val=2 → x.val≠0) :\n    "+seedClaim("i","x.val")+" := by\n"+
  "  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega\n  rcases hi with hi | hi | hi | hi\n";
 for(let i=0;i<4;i++){
  seeds+="  · have hiEq : i=(⟨"+i+",by decide⟩ : Fin 4) := Fin.ext hi\n    subst i\n"+
   "    have hx : "+Array.from({length:19},(_,x)=>"x.val="+x).join(" ∨ ")+" := by omega\n"+
   "    rcases hx with "+Array(19).fill("hx").join(" | ")+"\n";
  for(let x=0;x<19;x++){
   seeds+="    · have hxEq : x=(⟨"+x+",by decide⟩ : Fin 19) := Fin.ext hx\n      subst x\n";
   seeds+=i===2&&x===0?"      exact False.elim ((hc rfl) rfl)\n":"      exact seedCase"+i+"_"+pad(x)+" y z\n";
  }
 }
 seeds+="\n"+print("seed_triple_cover");
 add("Seeds",[mod+"SeedDefs",...Array.from({length:Math.ceil(casePairs.length/8)},(_,i)=>mod+"SeedCases"+pad(i))],seeds,"seed_cover");
 add("Finite",[mod+"Seeds",...Array.from({length:31},(_,i)=>mod+"Step"+(i+22))],
  "theorem emptyOne53 : oneAt53=[] := by\n  rfl\n\n"+
  "theorem emptyTwo53 : twoAt53=[] := by\n  rfl\n\n"+
  "theorem emptyThree53 : threeAt53=[] := by\n  rfl\n\n"+
  print("emptyOne53")+print("emptyTwo53")+print("emptyThree53"),"aggregate");
 ck(phases[31].one_count===0&&phases[31].two_count===0&&phases[31].three_count===0,"empty53 literals");
 return{schema:"p196-three-depth-four-root-generated-sources-v1",status:"NOT_INVOKED",namespace:ns,files,phases,parts,groups,seedCases,
  build_order:files.map(f=>f.module),source_generation_only:true,transition_model_calls:0,query_calls:0,Lean_invocations:0};
}
if(typeof module!=="undefined")module.exports={generateThreeDepthFourRootSources};
