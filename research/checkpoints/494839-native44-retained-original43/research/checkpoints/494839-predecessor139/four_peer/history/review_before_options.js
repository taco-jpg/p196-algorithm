function reviewFourFinite(texts,selection,parent,imports,restoration,H){
 const checks=[],declarations=[],lineage=[],norm=s=>s.replace(/\s+/g," ").trim(),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(name,value,detail){checks.push({name,pass:!!value,...(detail?{detail}:{})});if(!value)throw Error(name);}
 function extract(s){const ms=[...s.matchAll(/^(?:(private)\s+)?(theorem|def)\s+([A-Za-z0-9_']+)\b/gm)],out=[];for(let i=0;i<ms.length;i++){const m=ms[i];let end=i+1<ms.length?ms[i+1].index:s.length;const tail=s.slice(m.index,end),ctl=tail.slice(m[0].length).search(/^(?:end|set_option|namespace|open|#print)\b/m);if(ctl>=0)end=m.index+m[0].length+ctl;const text=s.slice(m.index,end).trim();out.push({name:m[3],kind:m[2],private:!!m[1],text,pin:H.pin(text)});}return out;}
 function parseTree(s){let i=0;const skip=()=>{while(/\s/.test(s[i]||"")&&i<s.length)i++;},eat=t=>{skip();if(s.slice(i,i+t.length)!==t)throw Error("Tree token "+i);i+=t.length;};function rec(){skip();if(s.slice(i,i+6)===".empty"){i+=6;return [];}eat("(");eat(".node");const left=rec();skip();const e=s.indexOf("]",i);const row=JSON.parse(s.slice(i,e+1));i=e+1;const right=rec();eat(")");return [...left,row,...right];}const rows=rec();skip();ck("Complete tree token consumption",i===s.length);return rows;}
 const prefix="P196.W20ScalarT240.Terminal22TenZeroTwelveCut",stem="source/"+prefix.replaceAll(".","/"),ns="W20ScalarT240.Terminal22TenZeroTwelveCut";
 const stages=selection.stages.filter(s=>s.phase<=36),width=s=>s<=24?12:s<=28?11:s<=32?10:9;
 ck("Exactly15 consecutive stages",stages.length===15&&stages.every((s,i)=>s.phase===22+i));
 ck("Empty36 with no needed late branch",stages.at(-1).states.length===0&&selection.stages.filter(s=>s.phase>36).every(s=>s.states.length===0&&s.edges.length===0));
 ck("Exactly four source rows",eq(stages[0].states,[0,1,2,9].map(y=>[18,11,6,13,16,15,9,7,6,1,12,y])));
 for(let j=0;j<stages.length;j++){const s=stages[j],old=parent.early_stages.find(x=>x.phase===s.phase);ck("Stage"+s.phase+" early provenance",s.parent_chain==="early_stages"&&!!old);ck("Stage"+s.phase+" exact rows by original indices",eq(s.states,s.parent_indices.map(i=>old.states[i])));
  if(j===0){ck("Exact initial parameter witnesses",eq(s.parent_indices,selection.seed_parameters.map(x=>x.parent_index)));continue;}
  const prev=stages[j-1],pm=new Map(prev.parent_indices.map((x,i)=>[x,i])),picked=old.edges.flatMap((e,i)=>pm.has(e[0])?[{e,i}]:[]),targets=[...new Set(picked.map(x=>x.e[2]))].sort((a,b)=>a-b),tm=new Map(targets.map((x,i)=>[x,i]));
  ck("Stage"+s.phase+" every reachable original target",eq(targets,s.parent_indices));ck("Stage"+s.phase+" exact original edge indices",eq(picked.map(x=>x.i),s.parent_edge_indices));ck("Stage"+s.phase+" exact local edges",eq(picked.map(({e})=>[pm.get(e[0]),e[1],tm.get(e[2])]),s.edges));
  ck("Stage"+s.phase+" actual carry domain",picked.every(({e})=>e[1]===0||e[1]===1));lineage.push({phase:s.phase,original_indices:s.parent_indices,original_edge_indices:s.parent_edge_indices,rows:s.states,edges:s.edges});
 }
 ck("Exactly30 Lean source files",Object.keys(texts).length===30);
 const maps={};for(const [path,o]of Object.entries(texts)){ck(path+" exact bytes",eq(H.pin(o.text),o.pin));ck(path+" namespace",o.text.includes("namespace "+ns+"\n")&&o.text.trim().endsWith("end "+ns));ck(path+" no proof escape",!/\b(sorry|admit|native_decide|unsafe|sorryAx)\b|^\s*axiom\s/m.test(o.text));
  const leaf=path.slice(stem.length).replace(".lean.txt",""),im=[...o.text.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]),expected=leaf==="Guards"?["P196.W20ScalarT240.PrefixTreeMembership"]:leaf==="Seeds"||leaf.startsWith("Tree")?[prefix+"Guards"]:[Number(leaf.slice(4))===22?prefix+"Seeds":prefix+"Tree"+Number(leaf.slice(4)),prefix+"Tree"+(Number(leaf.slice(4))+1)];
  ck(path+" exact imports",eq(im,expected));const ds=extract(o.text);maps[leaf]=new Map(ds.map(x=>[x.name,x]));declarations.push({path,source:o.pin,declarations:ds});
 }
 const guard="def targetGuard (s : Nat) (q : List Nat) : Bool := ((decide (headDigit q ∈ headDomain s) && (if s = 27 then decide (q.take 7 = [14,13,6,4,6,5,2]) else true)) && (if s = 36 then decide (q.getD 4 0 = 13) else true))";
 ck("Exact three guard factors",norm(maps.Guards.get("targetGuard").text)===guard);
 const sd=maps.Seeds,seed=sd.get("seed");ck("Exact seed function",norm(seed.text)==="def seed (y : Nat) : List Nat := [18,11,6,13,16,15,9,7,6,1,12,y]");
 ck("Exact bad seeds",eq(JSON.parse(sd.get("badSeeds").text.split(":=")[1]),stages[0].states));
 ck("Complete Nat seedCover",norm(sd.get("seedCover").text)==="theorem seedCover (y : Nat) (hy : y ∈ [0,1,2,9]) : seed y ∈ badSeeds := by simp only [List.mem_cons, List.mem_singleton] at hy rcases hy with rfl | rfl | rfl | rfl <;> decide");
 for(const s of stages.slice(1)){const ds=maps["Tree"+s.phase],tree=ds.get("pTree"+s.phase),rows=parseTree(tree.text.split(":=")[1].trim());ck("Tree"+s.phase+" exact saved rows",eq(rows,s.states));ck("Tree"+s.phase+" membership definition",norm(ds.get("pAt"+s.phase).text)===`def pAt${s.phase} : List (List Nat) := members pTree${s.phase}`);const keys=rows.map(q=>q.reduce((a,n)=>a*19n+BigInt(n),0n));ck("Tree"+s.phase+" fixed width and strict keys",rows.every(q=>q.length===width(s.phase)&&q.every(n=>Number.isInteger(n)&&0<=n&&n<=18))&&keys.every((x,i)=>i===0||keys[i-1]<x));}
 let parts=0;
 for(const s of stages.slice(0,-1)){const phase=s.phase,ds=maps["Step"+phase],src=phase===22?"badSeeds":"pAt"+phase,partDefs=[...ds.values()].filter(d=>d.private&&d.kind==="def"),names=partDefs.map(d=>d.name),rows=partDefs.map(d=>JSON.parse(d.text.split(":=")[1]));parts+=names.length;
  ck("Step"+phase+" every source row exactly once",eq(rows.flat(),s.states));ck("Step"+phase+" bounded parts",rows.every(x=>x.length>0&&x.length<=8));
  for(const name of names){const expected=`private theorem ${name}_step : treeStepClaim ${phase} ${name} pTree${phase+1} (targetGuard ${phase+1}) := by unfold treeStepClaim decide +kernel`;ck("Step"+phase+" complete closed claim "+name,norm(ds.get(name+"_step").text)===expected);}
  const joined=names.reduceRight((a,n)=>a?n+" ++ ("+a+")":n,""),proof=names.reduceRight((a,n)=>a?"And.intro ("+n+"_step c) ("+a+")":n+"_step c","");
  const expected=`theorem step${phase} : treeStepClaim ${phase} ${src} pTree${phase+1} (targetGuard ${phase+1}) := by have partition : ${src} = ${joined} := by rfl rw [partition] intro c ${names.length>1?"simp only [List.all_append, Bool.and_eq_true] ":""}exact ${proof}`;
  ck("Step"+phase+" full public proof",norm(ds.get("step"+phase).text)===expected);
 }
 const originals=[...restoration.foundation_bundle.selected,...restoration.original_objects];ck("Exactly26 retained originals",imports.original_records.length===26);for(const r of imports.original_records)ck("Unchanged original "+r.module,originals.some(o=>o.module===r.module&&eq(o,r)));
 const prints=Object.entries(texts).flatMap(([path,o])=>[...o.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>({path,name:x[1]})));
 ck("Exactly90 closed partitions",parts===90);ck("Exactly226 complete declarations",declarations.reduce((n,x)=>n+x.declarations.length,0)===226);ck("Exactly15 prints",prints.length===15);
 return {schema:"p196-four-y-finite30-independent-comparison-v1",status:"SOURCE_MATH_API_PASS_NOT_INVOKED",checks,counts:{sources:30,stages:15,rows:stages.reduce((n,s)=>n+s.states.length,0),edges:stages.reduce((n,s)=>n+s.edges.length,0),parts,declarations:226,prints:15,retained_originals:26},complete_declarations:declarations,complete_saved_lineage:lineage,original_records:imports.original_records,prints,execution:{Lean_invocations:0,transition_model_calls:0,original_object_reads:0}};
}
