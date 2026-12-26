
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

function parseCertificateDeclarations(s){
 const ms=[...s.matchAll(/^(private )?(def|theorem|inductive|abbrev) ([A-Za-z][A-Za-z0-9_]*)\b/gm)],map={};
 for(let i=0;i<ms.length;i++){
  const m=ms[i],next=ms[i+1];let end=next?.index??s.length;
  const print=s.indexOf("\n#print",m.index);if(print>=0&&print<end)end=print;
  const text=s.slice(m.index,end).trimEnd(),a=text.indexOf(":=");
  if(map[m[3]])throw new Error("duplicate declaration "+m[3]);
  map[m[3]]={name:m[3],private:!!m[1],kind:m[2],start:m.index,text,
   header:text.slice(0,a<0?text.length:a).trimEnd(),body:a<0?null:text.slice(a+2).trim()};
 }
 return map;
}
function parseSavedStateTrees(declarations) {
 const trees=new Map();
 for(const d of Object.values(declarations)){
  if(d.kind!=="def"||!new RegExp("^(private )?def "+d.name+" : StateTree$").test(d.header))continue;
  const src=d.body,tokens=[];let at=0;
  const re=/\s+|StateTree\.(?:node|empty)|[A-Za-z_][A-Za-z_0-9]*|\d+|[()⟨⟩,]/g;
  for(const m of src.matchAll(re)){if(m.index!==at)throw new Error("tree token gap "+d.name+" "+at);at=m.index+m[0].length;if(!/^\s+$/.test(m[0]))tokens.push(m[0]);}
  if(at!==src.length)throw new Error("tree suffix "+d.name);
  let i=0;
  const want=t=>{if(tokens[i++]!==t)throw new Error("tree expected "+t+" "+d.name);};
  function node(){
   const t=tokens[i++];
   if(t==="("){const v=node();want(")");return v;}
   if(t==="StateTree.empty")return {kind:"empty"};
   if(t==="StateTree.node"){
    want("⟨");const values=[];
    for(;;){const v=tokens[i++];if(!/^\d+$/.test(v||""))throw new Error("tuple value "+d.name);values.push(Number(v));
      if(tokens[i]==="⟩"){i++;break;}want(",");}
    return {kind:"node",values,left:node(),right:node()};
   }
   if(/^[A-Za-z_]\w*$/.test(t||""))return {kind:"ref",name:t};
   throw new Error("tree term "+t+" "+d.name);
  }
  const value=node();if(i!==tokens.length)throw new Error("tree trailing "+d.name);
  trees.set(d.name,value);
 }
 const memo=new Map(),active=new Set();
 function size(t){
  if(t.kind==="empty")return 0;
  if(t.kind==="node")return 1+size(t.left)+size(t.right);
  if(memo.has(t.name))return memo.get(t.name);
  if(active.has(t.name)||!trees.has(t.name))throw new Error("tree cycle or missing "+t.name);
  active.add(t.name);const n=size(trees.get(t.name));active.delete(t.name);memo.set(t.name,n);return n;
 }
 for(const name of trees.keys())size({kind:"ref",name});
 return {trees,size};
}
function verifyLeafAgainstTree(proofBody, tree, trees, context){
 let src=proofBody.replace(/^by\s+exact\s+/,""),at=0,points=0,empties=0;
 if(src===proofBody)throw new Error("leaf exact opener");
 const skip=()=>{while(at<src.length&&/\s/.test(src[at]))at++;};
 const consume=t=>{skip();if(!src.startsWith(t,at))throw new Error("proof token "+t+" at "+at);at+=t.length;};
 function resolve(t){const seen=new Set();while(t.kind==="ref"){if(seen.has(t.name)||!trees.has(t.name))throw new Error("proof tree reference");seen.add(t.name);t=trees.get(t.name);}return t;}
 function verify(t){
  t=resolve(t);
  if(t.kind==="empty"){consume("(by rfl)");empties++;return;}
  consume("(allStates_node_intro _ _ _ _");
  consume("(by apply cellCheck_from_columns");skip();
  const m=/^([A-Za-z_][A-Za-z_0-9.]*)\s+(\d+)\s+([A-Za-z_][A-Za-z_0-9]*)\s+⟨([^⟩]+)⟩\s*<;>\s*decide\)/.exec(src.slice(at));
  if(!m)throw new Error("point grammar at "+at);
  const vals=m[4].split(",").map(x=>{if(!/^\s*\d+\s*$/.test(x))throw new Error("point numeric literal");return Number(x);});
  if(m[1]!==context.target||Number(m[2])!==context.out||m[3]!==context.filter||JSON.stringify(vals)!==JSON.stringify(t.values))throw new Error("point context/state mismatch");
  at+=m[0].length;points++;verify(t.left);verify(t.right);consume(")");
 }
 verify(tree);skip();if(at!==src.length)throw new Error("leaf proof trailing "+src.slice(at,at+80));
 return {points,empty_branches:empties};
}
function runIndependentCertificateReview(input, h) {
 const checks=[],check=(name,pass,evidence={})=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw new Error(name);};
 const maps={},inverseRecords={},inverseSummary=[],claimRecords=[];
 const delta=input.inverse;
 for(const key of ["double","five"]){
  const f=input.files[key],before=f.original,after=f.source;
  check(key+" complete immutable file identities",h.gitBlob(before)===f.original_sha&&h.gitBlob(after)===f.source_sha);
  const file=delta.files.find(x=>x.old===f.original_sha&&x.new===f.source_sha);
  if(!file)throw new Error("missing inverse "+key);
  const es=[...file.edits].sort((a,b)=>a.offset-b.offset),parts=[],back=[],rr=[];
  let cursor=0,newCursor=0,shift=0;
  if(!file.edits.every((e,i)=>i===0||e.offset<file.edits[i-1].offset))throw new Error("descending offsets "+key);
  for(let i=0;i<es.length;i++){
   const e=es[i],at=e.offset+shift;
   if(e.offset<cursor||before.slice(e.offset,e.offset+e.old.length)!==e.old)throw new Error("old span "+key+" "+i);
   if(at<newCursor||after.slice(at,at+e.new.length)!==e.new)throw new Error("new span "+key+" "+i);
   parts.push(before.slice(cursor,e.offset),e.new);back.push(after.slice(newCursor,at),e.old);
   rr.push({ascending_stage:i+1,original_offset:e.offset,repaired_offset:at,kind:e.kind||"node_intro_api",name:e.name||null,
    old_chars:e.old.length,new_chars:e.new.length,old_fragment_git:h.gitBlob(e.old),new_fragment_git:h.gitBlob(e.new)});
   cursor=e.offset+e.old.length;newCursor=at+e.new.length;shift+=e.new.length-e.old.length;
  }
  parts.push(before.slice(cursor));back.push(after.slice(newCursor));
  check(key+" complete forward and inverse",parts.join("")===after&&back.join("")===before,{stages:es.length});
  inverseRecords[key]=rr;inverseSummary.push({file:key,stages:es.length,original:f.original_sha,repaired:f.source_sha,full_forward:true,full_inverse:true});
  maps[key]={original:parseCertificateDeclarations(before),current:parseCertificateDeclarations(after)};
  const {original:old,current:now}=maps[key];
  const defs=Object.values(old).filter(x=>x.kind!=="theorem"),theorems=Object.values(old).filter(x=>x.kind==="theorem");
  check(key+" all original data/inductive/abbrev declarations exact",defs.every(d=>now[d.name]?.text===d.text),{count:defs.length});
  check(key+" every original theorem full type exact",theorems.every(d=>now[d.name]?.header===d.header),{count:theorems.length});
  check(key+" inherited visibility and declaration order exact",
   JSON.stringify(Object.values(now).filter(x=>old[x.name]).map(x=>[x.name,x.kind,x.private]))===
   JSON.stringify(Object.values(old).map(x=>[x.name,x.kind,x.private])));
  check(key+" sole original import exact",JSON.stringify(before.match(/^import .+$/gm))===JSON.stringify(after.match(/^import .+$/gm)),{imports:after.match(/^import .+$/gm)});
  check(key+" resource and elaboration options exact",JSON.stringify(before.match(/^set_option .+$/gm))===JSON.stringify(after.match(/^set_option .+$/gm)),{options:after.match(/^set_option .+$/gm)});
  for(const name of ["stateKey","contains","allStates","cellCheck","stepCheck","allStates_of_contains","checked_transfer","initial_cut_membership"])
   check(key+" unchanged "+name,old[name].text===now[name].text,{git:h.gitBlob(now[name].text)});
  const endpoint=key==="five"?"five_row_residual_finite_certificate":"double_growth_residual_finite_certificate";
  check(key+" selected source/API/full type agree",f.api.full_declaration===f.full_type.trimEnd()&&now[endpoint].header===f.api.full_declaration&&f.api.explicit_arguments===0&&/^theorem \w+ :\n/.test(now[endpoint].header));
  check(key+" selected closed output arity exact",now[endpoint].header.split("∧").length===(key==="five"?12:13)&&f.api.output_fields===(key==="five"?12:13),{fields:f.api.output_fields});
  check(key+" whole public endpoint and subsequent source exact",after.slice(after.indexOf("theorem "+endpoint))===before.slice(before.indexOf("theorem "+endpoint)));
  check(key+" exact imported full example and axiom print",f.audit.includes(f.api.full_declaration.replace("theorem "+endpoint,"example")+" := by\n  exact "+endpoint)&&f.audit.includes("#print axioms "+endpoint));
  check(key+" API source, prior source and direct import correct",f.api.source_git_blob===f.source_sha&&f.api.previous_failed_source===f.original_sha&&after.includes("import "+f.api.import+"\n"));
  check(key+" direct Boolean node proof replaces unavailable projection",!after.includes("Bool.and_eq_true.mpr")&&after.includes("  change (f pivot && (allStates f left && allStates f right)) = true\n  rw [hp, hl, hr]"));
  check(key+" no new unsafe axiom or proof escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|elab|run_tac|implemented_by)\b/.test(after));
 }
 const {original:old,current:now}=maps.five,outer="(List.range 19).all fun x => ";
 check("five exact original inner checker at fixed coefficient",old.cellCheck.body.startsWith(outer)&&now.cellCheckAt.body===old.cellCheck.body.slice(outer.length));
 check("five retains exactly five binary ranges per coefficient",(now.cellCheckAt.body.match(/List\.range 2/g)||[]).length===5&&!now.cellCheckAt.body.includes("List.range 19"));
 const helper=now.cellCheck_from_columns.text;
 const assumptions=[...helper.matchAll(/\(h(\d+) : cellCheckAt target out need s (\d+) = true\)/g)].map(m=>[+m[1],+m[2]]);
 check("five all nineteen original coefficient hypotheses exact",JSON.stringify(assumptions)===JSON.stringify(Array.from({length:19},(_,i)=>[i,i])));
 check("five complete original range recovered by membership",helper.includes("apply List.all_eq_true.mpr\n  intro x hx\n  have hxlt : x < 19 := List.mem_range.mp hx")&&helper.includes("have hcases : "+Array.from({length:19},(_,i)=>"x = "+i).join(" ∨ ")+" := by omega"));
 check("five every coefficient branch consumes its matching hypothesis",helper.includes("rcases hcases with "+Array(19).fill("rfl").join(" | ")+"\n"+Array.from({length:19},(_,i)=>"  · exact h"+i).join("\n")));
 check("five only two new declarations and both private",Object.keys(now).filter(k=>!old[k]).join(",")==="cellCheckAt,cellCheck_from_columns"&&now.cellCheckAt.private&&now.cellCheck_from_columns.private);
 const trees=parseSavedStateTrees(old);
 let leaves=0,pivots=0,points=0,empties=0,maxLeaf=0;
 for(const d of Object.values(old)){
  if(d.kind!=="theorem")continue;
  const m=/^private theorem (\w+) :\s+allStates \(cellCheck ([\w.]+) (\d+) (\w+)\) (\w+) = true$/.exec(d.header);
  if(!m)continue;
  const context={target:m[2],out:+m[3],filter:m[4],component:m[5]},n=now[d.name];
  if(!n||n.header!==d.header||!trees.trees.has(context.component))throw new Error("cell header "+d.name);
  if(d.body==="by decide"){
   const result=verifyLeafAgainstTree(n.body,trees.trees.get(context.component),trees.trees,context);
   if(result.points!==trees.size({kind:"ref",name:context.component}))throw new Error("leaf size "+d.name);
   leaves++;points+=result.points;empties+=result.empty_branches;maxLeaf=Math.max(maxLeaf,result.points);
   claimRecords.push({name:d.name,kind:"leaf",context,state_positions:result.points,empty_branches:result.empty_branches,tree_shape_exact:true});
  }else{
   const prior=/^by\s+exact allStates_node_intro _ _ _ _ \(by decide\)\s+(\w+) (\w+)$/.exec(d.body);
   if(!prior)throw new Error("unsupported old cell proof "+d.name);
   let tree=trees.trees.get(context.component);
   while(tree.kind==="ref")tree=trees.trees.get(tree.name);
   if(tree.kind!=="node")throw new Error("pivot original");
   const ms=[...n.body.matchAll(/\(by apply cellCheck_from_columns ([\w.]+) (\d+) (\w+) ⟨([^⟩]+)⟩ <;> decide\)/g)];
   if(ms.length!==1)throw new Error("pivot point count");
   const p=ms[0],values=p[4].split(",").map(Number);
   if(p[1]!==context.target||+p[2]!==context.out||p[3]!==context.filter||JSON.stringify(values)!==JSON.stringify(tree.values)||n.body.replace(p[0],"(by decide)")!==d.body)throw new Error("pivot mismatch "+d.name);
   pivots++;points++;
   claimRecords.push({name:d.name,kind:"pivot",context,state_positions:1,original_child_proofs:[prior[1],prior[2]],exact_other_body:true});
  }
 }
 const changedFive=Object.values(old).filter(d=>now[d.name]?.text!==d.text).map(d=>d.name);
 const changedDouble=Object.values(maps.double.original).filter(d=>maps.double.current[d.name]?.text!==d.text).map(d=>d.name);
 const claimNames=new Set(claimRecords.map(x=>x.name));
 check("five changed originals exactly node-intro plus3969 saved cell claims",changedFive.length===3970&&changedFive.every(n=>n==="allStates_node_intro"||claimNames.has(n)));
 check("double only node-intro proof changes",changedDouble.length===1&&changedDouble[0]==="allStates_node_intro");
 check("all3972 full source inverse spans verified",inverseSummary.reduce((n,r)=>n+r.stages,0)===3972);
 check("all3969 original leaf and pivot maps verified",leaves===1990&&pivots===1979&&claimRecords.length===3969,{leaves,pivots});
 check("all original state and candidate positions preserved",points===11824&&points*19===224656&&points*19*32===7188992,{states:points,coefficients:points*19,carry_candidate_positions:points*19*32});
 check("exact point proof site count", (input.files.five.source.match(/by apply cellCheck_from_columns /g)||[]).length===points);
 check("five last transfer retains original geometry filter",old.keepCenter.text===now.keepCenter.text&&now.keepCenter.text.includes("CenterCompatible s x rn qn an bn pn")&&now.five_row_residual_finite_certificate.header.endsWith("stepCheck afterTail6 StateTree.empty 2 keepCenter = true"));
 check("double last transfer retains keepAll without added central premise",maps.double.current.double_growth_residual_finite_certificate.header.endsWith("stepCheck afterTail6 StateTree.empty 2 keepAll = true"));
 const publicTrees=Object.values(old).filter(x=>x.kind==="def"&&!x.private&&trees.trees.has(x.name)).map(x=>({name:x.name,states:trees.size({kind:"ref",name:x.name})}));
 return {schema:"p196-original194-two-certificate-independent-mechanical-v1",status:"PASS_SOURCE_STRUCTURE_NATIVE_PENDING",
 check_count:checks.length,passed:checks.filter(x=>x.pass).length,checks,inverseSummary,inverseRecords,claimRecords,
 counts:{leaf_claims:leaves,pivot_claims:pivots,claim_mappings:claimRecords.length,state_positions:points,
 coefficient_positions:points*19,carry_candidate_positions:points*19*32,coefficient_subgoals_per_state:19,
 binary_carry_choices:32,empty_leaf_branches:empties,max_old_leaf_states:maxLeaf},
 data:{five_tree_definitions:trees.trees.size,public_five_tree_sizes:publicTrees},
 source_scope:{predicate_evaluations:0,state_enumerations:0,native:0,compiler:0,provider:0,payload:0,ref:0},
 compiler_fit:"UNTESTED",overflow_location:"NOT_IDENTIFIED_FROM_SUPPLIED_DIAGNOSTIC"};
}
