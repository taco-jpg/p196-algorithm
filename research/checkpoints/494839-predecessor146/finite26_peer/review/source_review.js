function reviewFinite26Source(input,H){
 const checks=[],decls=[],trees=[],parts=[],publicClaims=[],sourceRows={};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 function ck(id,p,data){checks.push({id,pass:!!p,...(data===undefined?{}:{data})});if(!p)throw Error(id);}
 function parse(text,module){
  const hits=[...text.matchAll(/^(private )?(def|theorem|abbrev|inductive)\s+([A-Za-z0-9_]+)/gm)];
  return hits.map((m,i)=>{let full=text.slice(m.index,i+1<hits.length?hits[i+1].index:text.length);const x=full.search(/\n(?:#print axioms|end\b|\/--|\/-)/);if(x>=0)full=full.slice(0,x);full=full.trim();const k=full.indexOf(":=");const type=k<0?full:full.slice(0,k).trimEnd(),body=k<0?null:full.slice(k+2).trim();return{module,name:m[3],kind:m[2],private:!!m[1],full,type,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:body===null?null:H.pin(body)};});
 }
 function parseTree(body){
  const tokens=body.match(/\.empty|\.node|\[[0-9,\s]*\]|\(|\)/g)||[];
  ck("tree-lexical-exact:"+H.pin(body).git_blob,tokens.join("").replace(/\s/g,"")===body.replace(/\s/g,""));
  let i=0;
  function go(){const t=tokens[i++];if(t===".empty")return{rows:[],nodes:0,height:0};if(t!=="("||tokens[i++]!==".node")throw Error("tree constructor");const l=go();const row=JSON.parse(tokens[i++]);const r=go();if(tokens[i++]!==")")throw Error("tree closing");return{rows:[...l.rows,row,...r.rows],nodes:l.nodes+r.nodes+1,height:Math.max(l.height,r.height)+1};}
  const out=go();ck("tree-all-tokens:"+H.pin(body).git_blob,i===tokens.length);return out;
 }
 const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 ck("index-26",input.index.files.length===26&&input.sources.length===26);
 ck("phase-schedule",eq(input.selection.common.map(x=>x.phase),[21,23,25,27,29,31,33,35,37,39,41,43,45]));
 ck("selection-no-model-or-lean",input.selection.transition_model_calls===0&&input.selection.Lean_invocations===0&&input.selection.source21_raw_recomputed===false);
 for(const lev of input.selection.common){
  sourceRows[lev.phase]=[0,1].map(c=>lev.nodes.filter(n=>n.carry===c).map(n=>n.row).sort(cmp));
  for(const c of [0,1])ck("unique-phase-carry:"+lev.phase+":"+c,new Set(sourceRows[lev.phase][c].map(JSON.stringify)).size===sourceRows[lev.phase][c].length);
 }
 const modules=new Map(),allImports=[];
 for(let i=0;i<input.sources.length;i++){
  const rec=input.sources[i],ix=input.index.files[i];ck("full-source-pin:"+ix.module,pinEq(H.pin(rec.text),ix)&&pinEq(rec.pin,ix));
  const ds=parse(rec.text,ix.module),imports=[...rec.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  const prefix=imports.map(x=>"import "+x).join("\n")+"\n\nnamespace W20ScalarT240.Terminal21TenOneSixNineCut\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership CarryTaggedPrefixTransport TwoStepCarryTaggedPrefixTransport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
  ck("exact-module-header:"+ix.module,rec.text.startsWith(prefix));
  ck("exact-module-footer:"+ix.module,rec.text.endsWith("\n\nend W20ScalarT240.Terminal21TenOneSixNineCut\n"));
  ck("no-bypass:"+ix.module,!/\b(?:sorry|admit|unsafe|native_decide|axiom)\b/.test(rec.text.replace(/^#print axioms .*$/gm,"")));
  ck("no-unexpected-command:"+ix.module,!/^#(?:eval|check|reduce|synth|compile)/m.test(rec.text));
  ck("distinct-declaration-names:"+ix.module,new Set(ds.map(d=>d.name)).size===ds.length);
  modules.set(ix.module,{rec,ds,imports,prints:[...rec.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1])});decls.push(...ds);allImports.push({module:ix.module,imports});
 }
 const base="P196.W20ScalarT240.Terminal21TenOneSixNineCut";
 const g=modules.get(base+"Guards"),seed=modules.get(base+"Seeds");
 ck("guard-imports",eq(g.imports,["P196.W20ScalarT240.TwoStepCarryTaggedPrefixTransport","P196.W20ScalarT240.Terminal22N12OneCoefficientRestrictionGuards"]));
 ck("guard-names",eq(g.ds.map(x=>x.name),["targetGuard","members_selectTree"]));
 ck("guard-exact-definition",g.ds[0].full==="def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  Terminal22N12OneCoefficientRestriction.restrictionGuard s q");
 ck("selection-theorem-complete",g.ds[1].full==="theorem members_selectTree (c : Nat) (zero one : PrefixTree) :\n    members (selectTree c zero one)=selectRows c (members zero) (members one) := by\n  by_cases h : c=0\n  · simp only [selectTree,selectRows,if_pos h]\n  · simp only [selectTree,selectRows,if_neg h]");
 ck("guard-only-print",eq(g.prints,["members_selectTree"]));
 ck("seed-import",eq(seed.imports,[base+"Guards"]));
 ck("seed-three-declarations",eq(seed.ds.map(x=>x.name),["seed","pAt21_0","pAt21_1"]));
 ck("seed-row",eq(JSON.parse(seed.ds[0].body),[9,5,13,6,8,7,9,13,12,10,12,14])&&eq(JSON.parse(seed.ds[0].body),input.selection.source21));
 ck("seed-carry0-only",seed.ds[1].body==="[seed]"&&seed.ds[2].body==="[]"&&input.selection.source21_carry===0);
 ck("seed-saved-rows",eq(sourceRows[21],[[input.selection.source21],[]]));
 for(let s=23;s<=45;s+=2){
  const mod=modules.get(base+"Tree"+s);ck("tree-import:"+s,eq(mod.imports,[base+"Guards"]));
  ck("tree-four-declarations:"+s,eq(mod.ds.map(r=>r.name),["pTree"+s+"_0","pAt"+s+"_0","pTree"+s+"_1","pAt"+s+"_1"]));
  ck("tree-no-prints:"+s,mod.prints.length===0);
  for(let c=0;c<2;c++){
   const d=mod.ds[c*2],at=mod.ds[c*2+1],t=parseTree(d.body);
   ck("tree-type:"+s+":"+c,d.type==="def pTree"+s+"_"+c+" : PrefixTree");
   ck("tree-exact-members:"+s+":"+c,eq(t.rows,sourceRows[s][c]));
   ck("at-exact-definition:"+s+":"+c,at.full==="def pAt"+s+"_"+c+" : List (List Nat) := members pTree"+s+"_"+c);
   ck("tree-bounded-literal-rows:"+s+":"+c,t.rows.every(q=>q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
   if(s===45)ck("terminal-empty-tree:"+c,d.body===".empty");
   trees.push({phase:s,carry:c,source:mod.rec.pin,definition:d,parsed_rows:t.rows,nodes:t.nodes,height:t.height});
  }
 }
 const append=names=>names.reduceRight((acc,n)=>acc?n+" ++ ("+acc+")":n,"");
 const conjunction=names=>names.reduceRight((acc,n)=>acc?"And.intro ("+n+") ("+acc+")":n,"");
 for(let s=21;s<=43;s+=2){
  const mod=modules.get(base+"Step"+s),n=s+2;
  ck("step-imports:"+s,eq(mod.imports,[base+(s===21?"Seeds":"Tree"+s),base+"Tree"+n]));
  const privateDefs=mod.ds.filter(r=>r.private&&r.kind==="def"),privateProofs=mod.ds.filter(r=>r.private&&r.kind==="theorem"),publicProofs=mod.ds.filter(r=>!r.private);
  ck("partition-pair-count:"+s,privateDefs.length===privateProofs.length&&publicProofs.length===1);
  const names=[[],[]],flat=[[],[]];
  for(let c=0;c<2;c++){
   const ds=privateDefs.filter(r=>r.name.startsWith("part"+s+"_"+c+"_"));
   for(let j=0;j<ds.length;j++){
    const d=ds[j],name="part"+s+"_"+c+"_"+String(j).padStart(3,"0"),rows=JSON.parse(d.body),claim=privateProofs.find(r=>r.name===name+"_step");
    ck("part-name:"+name,d.name===name);
    ck("part-type:"+name,d.type==="private def "+name+" : List (List Nat)");
    ck("part-size:"+name,rows.length>0&&rows.length<=16);
    ck("part-exact-slice:"+name,eq(rows,sourceRows[s][c].slice(j*16,j*16+16)));
    ck("part-complete-claim:"+name,claim&&claim.full==="private theorem "+name+"_step :\n    twoStepClaim "+s+" "+(c===0?name:"[]")+" "+(c===1?name:"[]")+" pTree"+n+"_0 pTree"+n+"_1 (targetGuard "+(s+1)+") (targetGuard "+n+") := by\n  unfold twoStepClaim\n  decide +kernel");
    names[c].push(name);flat[c].push(...rows);parts.push({phase:s,carry:c,name,rows,definition:d,finite_claim:claim});
   }
   ck("parts-complete-source-carry:"+s+":"+c,eq(flat[c],sourceRows[s][c]));
  }
  let expected="theorem step"+s+" :\n    twoStepClaim "+s+" pAt"+s+"_0 pAt"+s+"_1 pTree"+n+"_0 pTree"+n+"_1 (targetGuard "+(s+1)+") (targetGuard "+n+") := by\n  intro c d e\n  by_cases hc : c.val=0\n";
  for(let c=0;c<2;c++){
   const pos=c===0?"if_pos":"if_neg",ns=names[c];
   if(!ns.length)expected+="  · simp only [selectRows,"+pos+" hc,pAt"+s+"_"+c+",members,List.all_nil]\n";
   else expected+="  · have partition : pAt"+s+"_"+c+"="+append(ns)+" := by rfl\n    simp only [selectRows,"+pos+" hc,partition,List.all_append,Bool.and_eq_true]\n    exact "+conjunction(ns.map(name=>"by simpa only [selectRows,"+pos+" hc] using ("+name+"_step c d e)"))+"\n";
  }
  ck("complete-public-proof:"+s,publicProofs[0].full===expected.trimEnd());
  ck("exact-public-print:"+s,eq(mod.prints,["step"+s]));
  const author=input.index.partitions.find(r=>r.phase===s);
  ck("partition-metadata:"+s,eq(author,{phase:s,target:n,kind:"two-step",parts:names.map(x=>x.length),source_rows:sourceRows[s].map(x=>x.length),target_rows:sourceRows[n].map(x=>x.length)}));
  publicClaims.push(publicProofs[0]);
 }
 ck("declaration-count155",decls.length===155);
 ck("part-count45",parts.length===45);
 ck("all-private90",decls.filter(d=>d.private).length===90);
 ck("all-public-theorems13",decls.filter(d=>d.kind==="theorem"&&!d.private).length===13);
 ck("all-prints13",[...modules.values()].reduce((a,m)=>a+m.prints.length,0)===13);
 ck("all-saved-nodes485",input.selection.common.reduce((a,l)=>a+l.nodes.length,0)===485);
 ck("all-index-counts",eq(input.index.counts,{sources:26,trees:12,steps:12,two_steps:12,closed_partitions:45,axiom_prints:13,carry_nodes:485}));
 const graphMap=new Map([...input.graph.original_records,...input.graph.source_records].map(r=>[r.module,r])),seen=new Set(),active=new Set(),order=[];
 function visit(m){if(seen.has(m)||!m.startsWith("P196."))return;ck("no-import-cycle:"+m,!active.has(m));const r=graphMap.get(m);ck("import-resolves:"+m,!!r);active.add(m);for(const n of r.imports)visit(n);active.delete(m);seen.add(m);order.push(m);}
 for(const r of input.index.files)visit(r.module);
 const closure=order.map(m=>graphMap.get(m)); const own=new Set(input.index.files.map(r=>r.module));
 for(const r of closure.filter(r=>r.kind==="retained_original")){
  const pool=input.basisRows.find(x=>x.module===r.module);ck("inherited-original-record:"+r.module,!!pool&&eq(r.record,pool));
  ck("inherited-original-imports:"+r.module,eq(r.imports,input.basisImports[r.module]));
 }
 for(const r of input.index.files){
  const graph=graphMap.get(r.module),mod=modules.get(r.module);ck("new-source-graph-pin:"+r.module,pinEq(r,graph.source));ck("new-source-graph-imports:"+r.module,eq(mod.imports,graph.imports));
 }
 const APIs=input.apiRecords;
 for(const a of APIs){
  const src=input.apiSources[a.source.git_blob];ck("complete-api-source:"+a.name,!!src&&pinEq(src.pin,a.source));
  ck("complete-api-body:"+a.name,src.text.includes(a.full));
  ck("complete-api-fullpin:"+a.name,pinEq(H.pin(a.full),a.full_pin));
  ck("complete-api-typepin:"+a.name,pinEq(H.pin(a.type),a.type_pin));
  ck("complete-api-bodypin:"+a.name,a.body===null?a.body_pin===null:pinEq(H.pin(a.body),a.body_pin));
 }
 return{schema:"p196-semantic-finite26-complete-source-comparison-v1",status:"STATIC_SOURCE_API_PASS_NOT_INVOKED",counts:{checks:checks.length,files:26,declarations:decls.length,private_declarations:90,public_theorems:13,prints:13,carry_trees:24,partitions:parts.length,saved_nodes:485,API_records:APIs.length,closure_nodes:closure.length,original_records:closure.filter(r=>r.kind==="retained_original").length,reused_source_records:closure.filter(r=>r.kind!=="retained_original"&&!own.has(r.module)).length},checks,complete_declarations:decls,complete_trees:trees,complete_partitions:parts,complete_public_claims:publicClaims,complete_API_records:APIs,source_imports:allImports,import_closure:closure,source_index:input.index,qualification:{model_or_selector_or_generator_evaluated:false,subject_invoked:false,finite_predicate_evaluated:false,literal_tree_parsing_only:true}};
}
