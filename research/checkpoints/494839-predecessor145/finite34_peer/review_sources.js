function reviewOneRootFinite34(input,H){
"use strict";
const J=JSON.stringify,eq=(a,b)=>J(a)===J(b),norm=s=>s.replace(/\s+/g," ").trim(),checks=[];
function ck(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error("Review check failed: "+id);}
const idx=input.index.value,D=input.selection.value,P=input.parent.value,F=input.projection.value;
const ns="W20ScalarT240.Terminal22TenOneTwoSevenCut",mp="P196."+ns;
const phases=[22,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53];
const depths={22:12,23:12,25:11,27:11,29:10,31:10,33:9,35:9,37:8,39:8,41:7,43:7,45:6,47:6,49:5,51:5,53:4};
const levels=D.common.concat(D.branches.B.slice(1)),rows={},decls=[],sourceRecords=[],treeRecords=[],partitionRecords=[],prints=[];
ck("34-source-count",input.sources.length===34&&idx.files.length===34);
ck("exact-phase-schedule",eq(levels.map(x=>x.phase),phases));
ck("source-index-pins",eq(idx.selection,input.selection.pin)&&eq(idx.generator,input.generator.pin));
for(const r of [input.index,input.selection,input.projection,input.generator,input.selector,input.boundary,input.receipt])ck("full-pin:"+r.pin.git_blob,eq(H.pin(r.text),r.pin));
ck("original-parent-complete-hash-record",input.parent.complete_original_text_hash_checked===true);
ck("root-exact",eq(D.root,{V:10,K:1,x:2,y:7,row:[18,11,6,13,16,15,9,7,6,2,2,7]}));
ck("root-original-558",D.original_root_index===558&&eq(P.parameters[558],D.root));
ck("root-excluded-prior",F.excluded_previous_survivors.some(x=>eq(x,D.root)));
ck("projection-parent",eq(F.source,input.boundary.value.new_filter)&&F.projection_only===true&&F.transition_model_calls===0);
ck("saved-only-qualification",D.transition_model_calls===0&&D.Lean_invocations===0&&D.status==="COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED");
ck("single-selector-execution",input.receipt.value.function_executions===1&&input.receipt.value.transition_model_calls===0&&input.receipt.value.Lean_invocations===0);
ck("receipt-pins",eq(input.receipt.value.program,input.selector.pin)&&eq(input.receipt.value.boundary,input.boundary.pin)&&eq(input.receipt.value.data,input.selection.pin));
ck("boundary-original",eq(input.boundary.value.original,input.parent.pin)&&eq(input.boundary.value.program,input.selector.pin));
function compare(a,b){for(let j=0;j<Math.min(a.length,b.length);j++){if(a[j]!==b[j])return a[j]-b[j];}return a.length-b.length;}
for(const l of levels){
 rows[l.phase]=[0,1].map(c=>l.nodes.filter(n=>n.carry===c).map(n=>n.row).sort(compare));
 ck("unique-carry-nodes:"+l.phase,new Set(l.nodes.map(n=>n.index+"/"+n.carry)).size===l.nodes.length);
 for(let c=0;c<2;c++){
  const a=rows[l.phase][c];
  ck("literal-domain:"+l.phase+"/"+c,a.every(q=>q.length===depths[l.phase]&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)));
  ck("unique-rows:"+l.phase+"/"+c,new Set(a.map(J)).size===a.length);
 }
}
ck("both-seed-inlets",eq(rows[22],[[D.root.row],[D.root.row]]));
ck("A-empty-all-phases",D.branches.A.every(s=>s.nodes.length===0&&s.edges.length===0));
ck("B45-exact-common45",[0,1].every(c=>eq(D.branches.B[0].nodes.filter(n=>n.carry===c).map(n=>n.row).sort(compare),rows[45][c])));
ck("empty53",rows[53][0].length===0&&rows[53][1].length===0);
function parseDecls(text,module){
 const marks=[...text.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)];
 return marks.map((m,i)=>{
  let full=text.slice(m.index,marks[i+1]?.index??text.length);
  full=full.split(/\n#print axioms |\nend /)[0].trimEnd();
  const cut=full.indexOf(":=");ck("declaration-separator:"+module+"."+m[3],cut>=0);
  const type=full.slice(0,cut).trimEnd(),body=full.slice(cut+2).trim();
  return{module,name:m[3],kind:m[2],private:!!m[1],full,type,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 });
}
const byModule=new Map();
for(let i=0;i<input.sources.length;i++){
 const s=input.sources[i],r=idx.files[i];
 ck("source-pin:"+r.module,eq(H.pin(s.text),{git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256})&&eq(s.pin,H.pin(s.text)));
 const imports=[...s.text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
 ck("import-list:"+r.module,eq(imports,r.imports));
 ck("module-wrapper:"+r.module,s.text.includes("namespace "+ns+"\n")&&s.text.endsWith("\nend "+ns+"\n"));
 ck("options:"+r.module,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 12000000","set_option maxRecDepth 100000"].every(t=>s.text.includes(t+"\n")));
 ck("no-shortcut:"+r.module,!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s.text.replace(/#print axioms[^\n]*/g,"")));
 const ds=parseDecls(s.text,r.module);decls.push(...ds);byModule.set(r.module,ds);
 const ps=[...s.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);prints.push(...ps.map(name=>({module:r.module,name})));
 sourceRecords.push({module:r.module,path:r.path,pin:s.pin,imports,declarations:ds.map(d=>({name:d.name,kind:d.kind,private:d.private,full_pin:d.full_pin,type_pin:d.type_pin,body_pin:d.body_pin})),prints:ps});
}
const get=(suffix,name)=>{const d=byModule.get(mp+suffix).find(x=>x.name===name);ck("declaration-found:"+suffix+"/"+name,!!d);return d;};
const guard=get("Guards","targetGuard");
const expectedGuard="((Terminal22N12OneCoefficientRestriction.restrictionGuard s q && (if 45≤s ∧ s≤53 then decide (q.take (profileWidth s)∈Terminal53.terminalDomain s) else true)) && (if s=53 then decide ((q.getD 1 0,q.getD 2 0)∈Terminal53CarryDomain.pairDomain) else true))";
ck("guard-full-expression",norm(guard.body)===norm(expectedGuard));
ck("guard-whole-parentheses",guard.body.startsWith("((")&&guard.body.endsWith("))"));
ck("tree-selector-full-proof",norm(get("Guards","members_selectTree").body)===norm("by by_cases h : c=0 · simp only [selectTree,selectRows,if_pos h] · simp only [selectTree,selectRows,if_neg h]"));
ck("bad-parameter-singleton",get("Seeds","badParameters").body==="[(10,1,2,7)]");
ck("seed-formula-exact",norm(get("Seeds","seed").body)==="[18,11,6,13,16,15,9,7,5+(V+K)/10,(V+1)%10+(V+K)%10,x,y]");
ck("seed-literal-exact",eq(JSON.parse(get("Seeds","badSeeds").body),[D.root.row]));
for(let c=0;c<2;c++)ck("seed-inlet-alias:"+c,get("Seeds","pAt22_"+c).body==="badSeeds");
ck("seed-map-full-proof",norm(get("Seeds","seed_mem").body)===norm("by have mapped : badSeeds=badParameters.map (fun p => seed p.1 p.2.1 p.2.2.1 p.2.2.2) := by rfl rw [mapped] exact List.mem_map.mpr ⟨(V,K,x,y),h,rfl⟩"));
function parseTree(body){
 const tokens=body.match(/\.empty|\.node|\(|\)|\[[0-9,\s]*\]/g)||[];
 ck("tree-tokens-complete:"+treeRecords.length,norm(tokens.join("")).replace(/\s/g,"")===body.replace(/\s/g,""));
 let i=0;
 function rec(){
  if(tokens[i]===".empty"){i++;return{rows:[],height:0,n:0};}
  if(tokens[i++]!=="("||tokens[i++]!==".node")throw Error("invalid tree syntax");
  const left=rec(),row=JSON.parse(tokens[i++]),right=rec();
  if(tokens[i++]!==")")throw Error("invalid closing tree syntax");
  ck("balanced-tree-node:"+treeRecords.length+"/"+i,Math.abs(left.n-right.n)<=1&&left.n===Math.floor((left.n+right.n+1)/2));
  return{rows:left.rows.concat([row],right.rows),height:1+Math.max(left.height,right.height),n:left.n+right.n+1};
 }
 const out=rec();ck("tree-consumed:"+treeRecords.length,i===tokens.length);return out;
}
for(const s of phases.slice(1)){
 const ds=byModule.get(mp+"Tree"+s);ck("tree-four-definitions:"+s,ds.length===4&&ds.every(d=>d.kind==="def"&&!d.private));
 for(let c=0;c<2;c++){
  const d=get("Tree"+s,"pTree"+s+"_"+c),p=parseTree(d.body);
  ck("tree-all-saved-rows:"+s+"/"+c,eq(p.rows,rows[s][c]));
  ck("members-alias:"+s+"/"+c,get("Tree"+s,"pAt"+s+"_"+c).body==="members pTree"+s+"_"+c);
  treeRecords.push({phase:s,carry:c,count:p.n,height:p.height,rows:p.rows,source:d.full_pin});
 }
}
function app(names){let r=names[names.length-1];for(let i=names.length-2;i>=0;i--)r=names[i]+" ++ ("+r+")";return r;}
function conjoin(terms){let r=terms[terms.length-1];for(let i=terms.length-2;i>=0;i--)r="And.intro ("+terms[i]+") ("+r+")";return r;}
for(let i=0;i<phases.length-1;i++){
 const s=phases[i],n=phases[i+1],single=s===22,claim=single?"taggedStepClaim":"twoStepClaim",args=single?"c d":"c d e",guards=single?"(targetGuard "+n+")":"(targetGuard "+(s+1)+") (targetGuard "+n+")",ds=byModule.get(mp+"Step"+s),pnames=[[],[]],parts=[[],[]];
 for(let c=0;c<2;c++){
  const defs=ds.filter(d=>d.kind==="def"&&d.name.startsWith("part"+s+"_"+c+"_"));
  for(let j=0;j<defs.length;j++){
   const d=defs[j],name="part"+s+"_"+c+"_"+String(j).padStart(3,"0"),qs=JSON.parse(d.body),th=get("Step"+s,name+"_step");
   ck("partition-name:"+s+"/"+c+"/"+j,d.name===name&&d.private);
   ck("partition-literal:"+name,eq(qs,rows[s][c].slice(j*16,(j+1)*16))&&qs.length>0&&qs.length<=16);
   const expected="private theorem "+name+"_step : "+claim+" "+s+" "+(c===0?name:"[]")+" "+(c===1?name:"[]")+" pTree"+n+"_0 pTree"+n+"_1 "+guards;
   ck("closed-universal-type:"+name,norm(th.type)===norm(expected));
   ck("closed-proof-body:"+name,norm(th.body)==="by unfold "+claim+" decide +kernel");
   pnames[c].push(name);parts[c].push(qs);
   partitionRecords.push({phase:s,target:n,carry:c,part:j,name,rows:qs,type:th.type,type_pin:th.type_pin,proof:th.body,proof_pin:th.body_pin});
  }
  ck("partition-full-cover:"+s+"/"+c,eq(parts[c].flat(),rows[s][c]));
 }
 const pub=get("Step"+s,"step"+s);
 ck("public-universal-type:"+s,norm(pub.type)===norm("theorem step"+s+" : "+claim+" "+s+" pAt"+s+"_0 pAt"+s+"_1 pTree"+n+"_0 pTree"+n+"_1 "+guards));
 let expected="by\n intro "+args+"\n by_cases hc : c.val=0\n";
 for(let c=0;c<2;c++){
  const pos=c===0?"if_pos":"if_neg",names=pnames[c];
  if(!names.length)expected+=" · simp only [selectRows,"+pos+" hc,pAt"+s+"_"+c+",members,List.all_nil]\n";
  else expected+=" · have partition : pAt"+s+"_"+c+"="+app(names)+" := by rfl\n simp only [selectRows,"+pos+" hc,partition,List.all_append,Bool.and_eq_true]\n exact "+conjoin(names.map(name=>"by simpa only [selectRows,"+pos+" hc] using ("+name+"_step "+args+")"))+"\n";
 }
 ck("complete-append-proof:"+s,norm(pub.body)===norm(expected));
 ck("no-other-step-declaration:"+s,ds.length===pnames.flat().length*2+1);
 const m={phase:s,target:n,kind:single?"single":"two-step",parts:pnames.map(x=>x.length),source_rows:rows[s].map(x=>x.length),target_rows:rows[n].map(x=>x.length)};
 ck("partition-index:"+s,eq(m,idx.partitions[i]));
}
ck("exact-total-declarations",decls.length===420);
ck("exact-total-parts",partitionRecords.length===166);
ck("exact-print-inventory",prints.length===18&&eq(prints.map(x=>x.name),["members_selectTree","seed_mem",...phases.slice(0,-1).map(s=>"step"+s)]));
ck("2343-literal-nodes",levels.reduce((n,l)=>n+l.nodes.length,0)===2343);
const graph=input.graph.value,nodes=[...graph.original_records,...graph.source_records],nodeMap=new Map(nodes.map(n=>[n.module,n]));
ck("graph-unique",nodeMap.size===nodes.length);
for(const r of sourceRecords){
 const n=nodeMap.get(r.module);ck("graph-source-binding:"+r.module,!!n&&eq(n.source,r.pin)&&eq(n.imports,r.imports));
}
const visiting=new Set(),done=new Set(),top=[];
function walk(m){if(graph.toolchain_imports.includes(m))return;if(done.has(m))return;ck("graph-node-present:"+m,nodeMap.has(m));ck("graph-acyclic:"+m,!visiting.has(m));visiting.add(m);for(const d of nodeMap.get(m).imports)walk(d);visiting.delete(m);done.add(m);top.push(m);}
for(const s of sourceRecords)walk(s.module);
return{schema:"p196-one-root-finite34-independent-source-comparison-v1",status:"SOURCE_REVIEW_PASS_NATIVE_NOT_INVOKED",scope:{sources:34,declarations:decls.length,private_declarations:decls.filter(d=>d.private).length,public_theorems:decls.filter(d=>d.kind==="theorem"&&!d.private).length,trees:32,tree_modules:16,steps:16,two_steps:15,partitions:166,prints:18,nodes:2343,closure:done.size,originals:top.filter(m=>nodeMap.get(m).kind==="retained_original").length},inputs:{index:input.index.pin,selection:input.selection.pin,generator:input.generator.pin,projection:input.projection.pin,parent:input.parent.pin,selector:input.selector.pin,boundary:input.boundary.pin,receipt:input.receipt.pin},checks,sourceRecords,complete_declarations:decls,complete_trees:treeRecords,complete_partitions:partitionRecords,prints,topological_order:top,qualifications:["Only literal text, arrays, and graph metadata were inspected.","No generator, selector, transition model, scalar compatibility computation, Lean, native_decide, or fixture was invoked.","Every closed decision remains an uninvoked proposed kernel obligation."]};
}
