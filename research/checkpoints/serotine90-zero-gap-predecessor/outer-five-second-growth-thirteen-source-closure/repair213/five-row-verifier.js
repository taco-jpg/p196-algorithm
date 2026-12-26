(function(){
"use strict";
const hash=(function(){
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}
;return {gitBlob,utf8};})();
const parser=(function(){
function insist(ok,message){if(!ok)throw new Error(message);}
function ws(p){while(p.i<p.s.length&&/\s/.test(p.s[p.i]))p.i++;}
function ident(p){ws(p);const m=p.s.slice(p.i).match(/^[A-Za-z_][A-Za-z0-9_.]*/);insist(m,"Identifier at "+p.i);p.i+=m[0].length;return m[0];}
function literal(p,t){ws(p);insist(p.s.startsWith(t,p.i),"Expected "+t+" at "+p.i);p.i+=t.length;}
function treeTerm(p){
 ws(p);const start=p.i;
 if(p.s[p.i]==="("||p.s.startsWith("StateTree.node",p.i)){
  const wrapped=p.s[p.i]==="(";if(wrapped)p.i++;literal(p,"StateTree.node");ws(p);
  const a=p.i;insist(p.s[p.i]==="⟨","Pivot at "+p.i);const end=p.s.indexOf("⟩",p.i);insist(end>=0,"Pivot end");
  const pivot=p.s.slice(a,end+1),values=pivot.slice(1,-1).split(",").map(x=>x.trim());
  insist(values.length===13&&values.every(x=>/^\d+$/.test(x)),"Thirteen literal pivot fields");
  p.i=end+1;const left=treeTerm(p),right=treeTerm(p);if(wrapped)literal(p,")");
  return {kind:"node",start,end:p.i,raw:p.s.slice(start,p.i),pivot,values:values.map(Number),left,right};
 }
 const name=ident(p);
 return {kind:name==="StateTree.empty"?"empty":"ref",name,start,end:p.i,raw:p.s.slice(start,p.i)};
}
function balanced(p){
 const start=p.i;insist(p.s[start]==="(","Balanced parenthesis opening");let depth=0;
 for(;p.i<p.s.length;p.i++){const c=p.s[p.i];if(c==="(")depth++;else if(c===")"){depth--;if(depth===0){p.i++;return {start,end:p.i,raw:p.s.slice(start,p.i)};}}}
 throw new Error("Unclosed tactic at "+start);
}
function proofTerm(p){
 ws(p);const start=p.i;
 if(p.s[p.i]==="("){
  if(/^\(\s*by\b/.test(p.s.slice(p.i)))return {kind:"tactic",...balanced(p)};
  p.i++;const term=proofTerm(p);literal(p,")");return {...term,outerStart:start,outerEnd:p.i};
 }
 if(p.s.startsWith("allStates_node_intro",p.i)){
  const prefixStart=p.i;literal(p,"allStates_node_intro");for(let k=0;k<4;k++)literal(p,"_");const prefixEnd=p.i;
  const hp=proofTerm(p),left=proofTerm(p),right=proofTerm(p);
  return {kind:"node",start,end:p.i,prefixStart,prefixEnd,hp,left,right};
 }
 const name=ident(p);return {kind:"ref",name,start,end:p.i,raw:p.s.slice(start,p.i)};
}
function structuralMap(source){
 const treeMatches=[...source.matchAll(/^(?:private )?def ([A-Za-z_][A-Za-z0-9_]*) : StateTree :=\s*/gm)];
 const trees=new Map();
 for(const m of treeMatches){const start=m.index+m[0].length,p={s:source,i:start},ast=treeTerm(p);const expression=source.slice(start,p.i);insist(/^\s*(?:(?:private )?(?:def|theorem)|\/--)/.test(source.slice(p.i)),"Entire tree definition "+m[1]);trees.set(m[1],{name:m[1],expression,ast,offset:m.index});}
 const declMatches=[...source.matchAll(/^(?:(private) )?(inductive|def|abbrev|theorem) ([A-Za-z_][A-Za-z0-9_]*)/gm)];
 const declarations=declMatches.map((m,i)=>({name:m[3],kind:m[2],private:!!m[1],start:m.index,end:i+1<declMatches.length?declMatches[i+1].index:source.length}));
 const header=/^private theorem ([A-Za-z_][A-Za-z0-9_]*) :\s*allStates (\([^\n]+\)) ([A-Za-z_][A-Za-z0-9_]*) = true := by\s+exact /;
 const proofs=new Map();
 for(const d of declarations){const body=source.slice(d.start,d.end);if(!body.includes("allStates_node_intro _ _ _ _"))continue;const m=body.match(header);insist(m,"All-states proof header "+d.name);const p={s:source,i:d.start+m[0].length},ast=proofTerm(p);insist(source.slice(p.i,d.end).trim()==="","Entire proof term "+d.name);proofs.set(d.name,{...d,predicate:m[2],tree:m[3],bodyStart:d.start+m[0].length,ast});}
 function resolve(ast,seen=[]){if(ast.kind!=="ref")return ast;insist(!seen.includes(ast.name),"Acyclic tree "+ast.name);insist(trees.has(ast.name),"Known tree "+ast.name);return resolve(trees.get(ast.name).ast,[...seen,ast.name]);}
 const edits=[],rows=[],edges=[];let emptyProofs=0,maxProofDepth=0,maxLiteralTreeDepth=0;
 function treeDepth(ast){if(ast.kind!=="node")return 0;return 1+Math.max(treeDepth(ast.left),treeDepth(ast.right));}
 for(const t of trees.values())maxLiteralTreeDepth=Math.max(maxLiteralTreeDepth,treeDepth(t.ast));
 function walk(proof,tree,predicate,owner,path,depth){
  maxProofDepth=Math.max(maxProofDepth,depth);
  if(proof.kind==="ref"){
   insist(tree.kind==="ref","Named child is an actual named tree "+owner+" "+path);
   const child=proofs.get(proof.name);insist(child&&child.predicate===predicate&&child.tree===tree.name,"Named child correspondence "+owner+" "+proof.name);
   edges.push({owner,path,proof:proof.name,tree:tree.name});return;
  }
  const resolved=resolve(tree);
  if(resolved.kind==="empty"){insist(proof.kind==="tactic"&&/^\(\s*by\s+rfl\s*\)$/.test(proof.raw),"Empty child proof "+owner);emptyProofs++;return;}
  insist(proof.kind==="node"&&resolved.kind==="node","Node shape "+owner+" "+path);
  const hpExpected="(by apply cellCheck_from_columns "+predicate.slice("(cellCheck ".length,-1)+" "+resolved.pivot+" <;> decide)";
  insist(predicate.startsWith("(cellCheck "),"Cell predicate "+owner);
  insist(proof.hp.kind==="tactic"&&proof.hp.raw.replace(/\s+/g," ")===hpExpected.replace(/\s+/g," "),"Exact existing pivot proof "+owner+" "+path);
  const before=source.slice(proof.prefixStart,proof.prefixEnd);insist(before==="allStates_node_intro _ _ _ _","Exact four holes");
  const after="allStates_node_intro "+predicate+" "+resolved.pivot+" "+resolved.left.raw+" "+resolved.right.raw;
  edits.push({start:proof.prefixStart,end:proof.prefixEnd,before,after,owner,path});
  rows.push({owner,path,predicate,pivot:resolved.values,left:resolved.left.raw,right:resolved.right.raw,start:proof.prefixStart,end:proof.prefixEnd});
  walk(proof.left,resolved.left,predicate,owner,path+"L",depth+1);
  walk(proof.right,resolved.right,predicate,owner,path+"R",depth+1);
 }
 for(const p of proofs.values()){insist(trees.has(p.tree),"Top tree exists "+p.name);walk(p.ast,{kind:"ref",name:p.tree},p.predicate,p.name,"",1);}
 edits.sort((a,b)=>a.start-b.start);
 for(let i=1;i<edits.length;i++)insist(edits[i-1].end<=edits[i].start,"Non-overlapping edits");
 let rebuilt="",at=0;for(const e of edits){rebuilt+=source.slice(at,e.start)+e.after;at=e.end;}rebuilt+=source.slice(at);
 insist(edits.length===source.split("allStates_node_intro _ _ _ _").length-1,"All applications accounted");
 return {rebuilt,edits,rows,edges,summary:{treeDefinitions:trees.size,declarations:declarations.length,proofDeclarations:proofs.size,nodeApplications:edits.length,namedChildProofs:edges.length,emptyProofs,maxProofDepth,maxLiteralTreeDepth},declarations,treeDefinitions:[...trees.values()].map(t=>({name:t.name,expression:t.expression,offset:t.offset}))};
}
return {structuralMap,treeTerm,proofTerm};
})();

function verifyFiveRowRepair(input){
 const checkRows=[];
 function check(name,condition,details=null){if(!condition)throw new Error("FAILED: "+name);checkRows.push({name,status:"PASS",details});}
 const original=input.original,selected=input.selected,journal=JSON.parse(input.journal),api=JSON.parse(input.api),priorApi=JSON.parse(input.prior_api);
 check("original source identity",hash.gitBlob(original)==="ae81e8518039254d34bc42ca0143619cb79798d7");
 check("selected source identity",hash.gitBlob(selected)==="a1e3f417cfde612cce04f7634c3698af9a5e6f7c");
 check("three separated source stages",journal.source_stages.length===3&&journal.source_stages.map(x=>x.name).join("|")==="explicit_existing_state_tree_arguments|separate_boolean_rfl_closure|separate_ordinary_milestone_checks");
 check("explicit offset unit",journal.offset_units==="ECMAScript UTF-16 code units");
 function forward(s,stage){
  let cursor=0,shift=0;const parts=[];
  for(const e of stage.edits){
   checkPoint(e.start>=cursor&&s.slice(e.start,e.end)===e.before,"forward input");
   checkPoint(e.after_start===e.start+shift&&e.after_end===e.after_start+e.after.length,"forward offsets");
   parts.push(s.slice(cursor,e.start),e.after);cursor=e.end;shift+=e.after.length-e.before.length;
  }
  parts.push(s.slice(cursor));return parts.join("");
 }
 function reverse(s,stage){
  let cursor=0;const parts=[];
  for(const e of stage.edits){checkPoint(e.after_start>=cursor&&s.slice(e.after_start,e.after_end)===e.after,"inverse input");parts.push(s.slice(cursor,e.after_start),e.before);cursor=e.after_end;}
  parts.push(s.slice(cursor));return parts.join("");
 }
 function checkPoint(ok,message){if(!ok)throw new Error(message);}
 let current=original;const versions=[original],stageChecks=[];
 for(const stage of journal.source_stages){
  const before=current;checkPoint(hash.gitBlob(before)===stage.before_git_blob,"stage baseline hash");
  current=forward(before,stage);checkPoint(hash.gitBlob(current)===stage.after_git_blob,"stage result hash");
  checkPoint(reverse(current,stage)===before,"whole exact stage inverse");
  versions.push(current);stageChecks.push({name:stage.name,before:stage.before_git_blob,after:stage.after_git_blob,edits:stage.edits.length,forward:true,inverse:true});
 }
 check("all complete source forwards and inverses",current===selected,stageChecks);
 for(let i=journal.source_stages.length-1;i>=0;i--)current=reverse(current,journal.source_stages[i]);
 check("entire selected source restores original",current===original);
 check("exact source edit cardinalities",journal.source_stages[0].edits.length===11824&&journal.source_stages[1].edits.length===1&&journal.source_stages[2].edits.length===14&&journal.source_edit_count===11839);
 const mapped=parser.structuralMap(original),parsedSelected=parser.structuralMap(versions[2]);
 check("all original applications structurally resolved",mapped.summary.nodeApplications===11824&&mapped.summary.proofDeclarations===3969,mapped.summary);
 check("every explicit replacement independently reconstructed",mapped.rebuilt===versions[1]);
 const projected=journal.source_stages[0].edits.map(({start,end,before,after,owner,path})=>({start,end,before,after,owner,path}));
 check("all positioned replacements match structural reconstruction",JSON.stringify(projected)===JSON.stringify(mapped.edits));
 check("all exact named-child proof interfaces",mapped.summary.namedChildProofs===3958&&mapped.edges.length===3958);
 check("all exact empty-child proofs",mapped.summary.emptyProofs===11835);
 check("local proof and literal tree depths measured",mapped.summary.maxProofDepth===5&&mapped.summary.maxLiteralTreeDepth===4);
 check("all original StateTree declarations retained",mapped.treeDefinitions.length===2958&&JSON.stringify(mapped.treeDefinitions.map(({name,expression})=>({name,expression})))===JSON.stringify(parsedSelected.treeDefinitions.map(({name,expression})=>({name,expression}))));
 check("no unwrapped multi-argument child term introduced",mapped.rows.every(r=>(!r.left.startsWith("StateTree.node"))&&(!r.right.startsWith("StateTree.node"))));
 check("all existing pivot proofs preserved",mapped.rows.length===11824&&mapped.rows.every(r=>r.pivot.length===13));
 check("no inferred four-argument application remains",!selected.includes("allStates_node_intro _ _ _ _"));
 const originalDs=mapped.declarations,newDs=parsedSelected.declarations,newByName=new Map(newDs.map(d=>[d.name,d])),changed=new Set(mapped.rows.map(r=>r.owner));
 check("declaration inventory unchanged",originalDs.length===6959&&JSON.stringify(originalDs.map(d=>[d.kind,d.name,d.private]))===JSON.stringify(newDs.map(d=>[d.kind,d.name,d.private])));
 let untouched=0,publicBodies=0,publicHeaders=0,privateHeaders=0;
 for(const d of originalDs){
  const nd=newByName.get(d.name),before=original.slice(d.start,d.end),after=versions[2].slice(nd.start,nd.end);
  if(!changed.has(d.name)&&d.name!=="allStates_node_intro"){checkPoint(before===after,"unchanged declaration "+d.name);untouched++;}
  if(!d.private&&d.name!=="allStates_node_intro"){checkPoint(before===after,"unchanged public body "+d.name);publicBodies++;}
  if(d.kind==="theorem"){
   const a=before.indexOf(":="),b=after.indexOf(":=");checkPoint(a>=0&&b>=0&&before.slice(0,a)===after.slice(0,b),"theorem full header "+d.name);
   if(d.private)privateHeaders++;else publicHeaders++;
  }
 }
 check("all non-target declarations byte-exact",untouched===2989,{unchanged:untouched});
 check("all other public declarations byte-exact",publicBodies===27,{unchanged:publicBodies});
 check("all public and private theorem types byte-exact",publicHeaders>0&&privateHeaders>3969,{public:publicHeaders,private:privateHeaders});
 function declBody(name,source,ds){const d=ds.find(x=>x.name===name);checkPoint(!!d,"declaration "+name);return source.slice(d.start,d.end);}
 const nodeBefore=declBody("allStates_node_intro",original,originalDs),nodeAfter=declBody("allStates_node_intro",versions[2],newDs);
 check("Boolean closure changes only one rfl",nodeAfter===nodeBefore.replace("  rw [hp, hl, hr]\n","  rw [hp, hl, hr]\n  rfl\n"));
 check("nineteen-column cell proof splitter byte-exact",declBody("cellCheck_from_columns",original,originalDs)===declBody("cellCheck_from_columns",versions[2],newDs));
 check("fixed-cell predicate byte-exact",declBody("cellCheckAt",original,originalDs)===declBody("cellCheckAt",versions[2],newDs));
 const cells=s=>[...s.matchAll(/\(by apply cellCheck_from_columns [^\n]*? <;> decide\)/g)].map(m=>m[0]);
 check("all 11824 saved finite cell proof bodies byte-exact",cells(original).length===11824&&JSON.stringify(cells(original))===JSON.stringify(cells(selected)));
 const options=s=>s.split("\n").filter(x=>x.startsWith("set_option "));
 check("all resource and elaboration options unchanged",JSON.stringify(options(original))===JSON.stringify(options(selected)),options(selected));
 const imports=s=>s.split("\n").filter(x=>x.startsWith("import "));
 check("sole import unchanged",imports(original).length===1&&JSON.stringify(imports(original))===JSON.stringify(imports(selected)));
 const prints=s=>s.split("\n").filter(x=>x.startsWith("#print "));
 check("axiom print list unchanged",JSON.stringify(prints(original))===JSON.stringify(prints(selected)));
 const markers=selected.split("\n").filter(x=>x.startsWith("#check "));
 check("only fourteen bounded ordinary markers",markers.length===14&&JSON.stringify(markers)===JSON.stringify(api.source_milestone_checks)&&!original.includes("\n#check "));
 const newCommands=selected.split("\n").filter(x=>/^(?:unsafe |axiom |constant |elab |macro |syntax |#eval|#reduce)/.test(x));
 check("no unsafe or executable metaprogram introduced",newCommands.length===0&&!/\b(?:sorry|admit|native_decide)\b/.test(selected));
 check("closed full twelve-conjunct type unchanged",input.full_type.trimEnd()===api.full_declaration&&api.explicit_arguments===0&&api.output_fields===12&&api.full_declaration===priorApi.full_declaration&&(api.full_declaration.match(/∧/g)||[]).length===11);
 check("selected full public declaration present exactly",selected.split(api.full_declaration+" := by").length===2);
 const resultType=input.full_type.slice(input.full_type.indexOf(":\n")+2).trimEnd();
 check("unchanged imported audit asserts entire result",input.audit.includes("example :\n"+resultType+" := by\n  exact five_row_residual_finite_certificate"));
 check("full type and audit identities unchanged",hash.gitBlob(input.full_type)==="4888af4ade9e88e25530228181d0a5137dbe5cf7"&&hash.gitBlob(input.audit)==="578fa9114b94d5138772d69e517f255b5eddff7b");
 check("complete API metadata inverse",journal.api_stage.before===input.prior_api&&journal.api_stage.after===input.api&&hash.gitBlob(input.prior_api)===journal.api_stage.before_git_blob&&hash.gitBlob(input.api)===journal.api_stage.after_git_blob);
 check("API binds exact repaired source and prior provenance",api.source_git_blob===hash.gitBlob(selected)&&api.previous_failed_source===hash.gitBlob(original)&&api.previous_api_git_blob===hash.gitBlob(input.prior_api));
 check("nonempty exact support theorem type",api.support_full_types.allStates_node_intro.length>100&&selected.includes(api.support_full_types.allStates_node_intro+" := by"));
 check("imported geometry binding remains exact",api.imported_source_binding.source_git_blob==="ea4012b96675e27403b6cdb61553cc9f2f7bcc42"&&api.imported_source_binding.module===priorApi.import);
 check("original213 saved log identity",hash.gitBlob(input.saved_log)==="b72778aec88350f96e7c912985275b6f477ce55c");
 check("original unlocalized stack diagnostic preserved",input.saved_log.includes("Stack overflow detected. Aborting.")&&input.saved_log.includes("Lean exited with code 134")&&!/ZeroGapNineFifteenFiveRowCertificates\.lean:\d+:\d+:/.test(input.saved_log));
 check("separate source precaution is documented",api.structural_repair.boolean_rfl_added_separately&&api.original213_failure.declaration_location===null&&api.original213_failure.localized_cause===null);
 check("no runtime-fit or acceptance assertion",api.structural_repair.compiler_fit==="UNTESTED"&&api.status==="REPAIRED_SOURCE_NATIVE_PENDING"&&Object.values(api.scope).every(x=>x===false));
 check("selected source below eight MiB",hash.utf8(selected).length<8*1024*1024,{bytes:hash.utf8(selected).length});
 return {schema:"p196-fiverow-explicit-state-tree-mechanical-review-v1",status:"PASS",checks:checkRows.length,results:checkRows,source_structural_summary:mapped.summary,source_bytes:{before:hash.utf8(original).length,after:hash.utf8(selected).length},native_executions:0,finite_candidate_checks:0,proof_bindings:mapped.rows,named_child_bindings:mapped.edges};
}
return {verifyFiveRowRepair};

})()
