"use strict";
function generateTerminalLateCutSources(data) {
 const stem="Terminal53PersistentThreeColumnLateCut";
 const mod="P196.W20ScalarT240."+stem,ns="W20ScalarT240."+stem;
 const files=[],phases=[],parts=[],groups=[];
 const ck=(p,m)=>{if(!p)throw Error("GENERATION_BOUNDARY: "+m);};
 const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const row=q=>"["+q.join(",")+"]",rows=qs=>"["+qs.map(row).join(",\n  ")+"]",pad=n=>String(n).padStart(3,"0");
 const tuple=xs=>xs.length===1?xs[0]:"⟨"+xs.join(", ")+"⟩";
 function tree(qs){if(!qs.length)return".empty";const m=Math.floor(qs.length/2);return"(.node "+tree(qs.slice(0,m))+" "+row(qs[m])+" "+tree(qs.slice(m+1))+")";}
 function pre(imports){return imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixTreeMembership\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";}
 function add(suffix,imports,body,kind,phase=null){const module=mod+suffix,text=pre(imports)+body+"\nend "+ns+"\n";files.push({module,path:"source/"+module.replaceAll(".","/")+".lean.txt",suffix,kind,phase,imports,prior_status:"NOT_INVOKED",text});}
 const print=n=>"#print axioms "+n+"\n";
 const claim=(s,src)=>"treeStepClaim "+s+" "+src+" tree"+(s+1)+" (headGuard "+(s+1)+")";
 ck(data.status==="SAVED_NEGATIVE_CLOSURE_FINITE_NOT_INVOKED","exact extraction status");
 ck(data.counts.initial_keys===218&&data.counts.physical_rows===8118&&data.counts.positive_records_selected===0,"exact negative scope");
 ck(JSON.stringify(data.phase_interval)==="[53,65]"&&data.levels.length===13,"exact phases");
 add("Guards",["P196.W20ScalarT240.PrefixTreeMembership","P196.W20ScalarT240.HeadDomains"],
  "def headGuard (s : Nat) (q : List Nat) : Bool :=\n  decide (q.getD 0 0 ∈ headDomain s)\n","guard");
 for(let s=53;s<=65;s++){
  const l=data.levels[s-53],qs=l.rows.map(q=>q.slice());
  ck(l.phase===s,"ordered phase");
  const depth=7-Array.from({length:s-53},(_,i)=>53+i).filter(t=>t%4===0).length;
  ck(l.depth===depth&&qs.every(q=>q.length===depth&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)),"depth and digit bounds");
  for(let i=1;i<qs.length;i++)ck(cmp(qs[i-1],qs[i])<0,"unique sorted full physical prefixes");
  add("Tree"+s,[mod+"Guards"],"def tree"+s+" : PrefixTree :=\n  "+tree(qs)+"\n\n"+
   "def at"+s+" : List (List Nat) := members tree"+s+"\n","phase_tree",s);
  phases.push({phase:s,depth,rows:qs,count:qs.length});
 }
 for(const p of phases.filter(p=>p.phase<65)){
  const s=p.phase,chunks=[];for(let i=0;i<p.rows.length;i+=32)chunks.push(p.rows.slice(i,i+32));
  for(let gi=0;gi<Math.ceil(chunks.length/8);gi++){
   let body="";const cs=[];
   for(let ci=gi*8;ci<Math.min((gi+1)*8,chunks.length);ci++){
    const src="partRows"+s+"_"+pad(ci),thm="partStep"+s+"_"+pad(ci);
    body+="def "+src+" : List (List Nat) :=\n  "+rows(chunks[ci])+"\n\n"+
     "theorem "+thm+" :\n    "+claim(s,src)+" := by\n  unfold treeStepClaim\n  decide +kernel\n\n"+print(thm)+"\n";
    const r={phase:s,part:ci,source:src,theorem:thm,rows:chunks[ci]};parts.push(r);cs.push(r);
   }
   const src="groupRows"+s+"_"+pad(gi),thm="groupStep"+s+"_"+pad(gi);
   body+="def "+src+" : List (List Nat) :=\n  "+cs.map(c=>c.source).join(" ++ ")+"\n\n"+
    "theorem "+thm+" :\n    "+claim(s,src)+" := by\n  intro c\n";
   if(cs.length===1)body+="  exact "+cs[0].theorem+" c\n";
   else body+="  simp only ["+src+", List.all_append, Bool.and_eq_true]\n  exact "+tuple(cs.map(c=>c.theorem+" c"))+"\n";
   body+="\n"+print(thm);
   const suffix="Group"+s+"_"+pad(gi);
   add(suffix,[mod+"Tree"+(s+1)],body,"phase_group",s);
   groups.push({phase:s,group:gi,source:src,theorem:thm,module:mod+suffix,parts:cs.map(c=>c.part),rows:cs.flatMap(c=>c.rows)});
  }
 }
 for(let s=53;s<=64;s++){
  const gs=groups.filter(g=>g.phase===s);
  let body="theorem partition"+s+" : at"+s+" =\n    "+(gs.length?gs.map(g=>g.source).join(" ++ "):"[]")+" := by\n  "+(gs.length?"decide +kernel":"rfl")+"\n\n"+
   "theorem step"+s+" :\n    "+claim(s,"at"+s)+" := by\n  intro c\n";
  if(!gs.length)body+="  rfl\n";
  else{
   body+="  rewrite [partition"+s+"]\n";
   if(gs.length===1)body+="  exact "+gs[0].theorem+" c\n";
   else body+="  simp only [List.all_append, Bool.and_eq_true]\n  exact "+tuple(gs.map(g=>g.theorem+" c"))+"\n";
  }
  body+="\n"+print("partition"+s)+print("step"+s);
  add("Step"+s,[mod+"Tree"+s,mod+"Tree"+(s+1),...gs.map(g=>g.module)],body,"phase_step",s);
 }
 ck(phases[0].count===218&&phases[12].count===0,"initial and terminal scope");
 add("Finite",Array.from({length:12},(_,i)=>mod+"Step"+(53+i)),
  "/-- The extracted negative closure reaches no phase65 physical prefix. -/\n"+
  "theorem empty65 : at65=[] := by\n  rfl\n\n"+print("empty65"),"aggregate");
 return{schema:"p196-terminal65-generated-finite-sources-v1",status:"NOT_INVOKED",namespace:ns,files,phases,parts,groups,
  build_order:files.map(f=>f.module),source_generation_only:true,query_calls:0,transition_arithmetic_calls:0,Lean_invocations:0};
}
