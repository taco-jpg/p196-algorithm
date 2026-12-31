return function verifyFlatTen(I, M, peerInputs, H) {
"use strict";
const out=[];
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ok=(id,pass,detail)=>out.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const same=(id,a,b)=>ok(id,equal(a,b),equal(a,b)?undefined:{actual:a,expected:b});
function mask(s) {
 const a=s.split("");let block=0,str=false,line=false;
 for(let i=0;i<s.length;i++){
  if(line){if(s[i]==="\n")line=false;else a[i]=" ";continue;}
  if(block){if(s.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";block++;i++;}
   else if(s.slice(i,i+2)==="-/"){a[i]=a[i+1]=" ";block--;i++;}
   else if(s[i]!=="\n"&&s[i]!=="\r")a[i]=" ";continue;}
  if(str){if(s[i]==="\\"&&i+1<s.length){a[i]=a[i+1]=" ";i++;continue;}
   if(s[i]==='"')str=false;if(s[i]!=="\n"&&s[i]!=="\r")a[i]=" ";continue;}
  if(s.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";block=1;i++;}
  else if(s.slice(i,i+2)==="--"){a[i]=a[i+1]=" ";line=true;i++;}
  else if(s[i]==='"'){a[i]=" ";str=true;}
 }
 if(block||str)throw Error("Unclosed lexical content");
 return a.join("");
}
const norm=s=>mask(s).replace(/\s+/g," ").trim();
function topToken(s,token){
 const t=mask(s),stack=[];
 for(let i=0;i<=t.length-token.length;i++){
  if(stack.length===0&&t.slice(i,i+token.length)===token)return i;
  if("([{".includes(t[i]))stack.push(t[i]);
  else if(")]}".includes(t[i])){
   const open=stack.pop();if("([{".indexOf(open)!==")]}".indexOf(t[i]))throw Error("Unbalanced syntax text");
  }
 }
 return -1;
}
function binderArgs(s){
 const a=[];let p=0;
 while(p<s.length){
  while(/\s/.test(s[p]||""))p++;
  if(p===s.length)break;
  if(!"([{".includes(s[p]))throw Error("Unexpected top-level binder text");
  const start=p,stack=[s[p++]];let colon=-1;
  for(;p<s.length&&stack.length;p++){
   if("([{".includes(s[p]))stack.push(s[p]);
   else if(")]}".includes(s[p])){const open=stack.pop();if("([{".indexOf(open)!==")]}".indexOf(s[p]))throw Error("Binder mismatch");}
   else if(s[p]===":"&&stack.length===1&&colon<0)colon=p;
  }
  if(stack.length||colon<0)throw Error("Incomplete binder");
  a.push(...s.slice(start+1,colon).trim().split(/\s+/));
 }
 return a;
}
function sourceDecl(s,name){
 const ms=mask(s),rx=new RegExp("^(?:private |protected |noncomputable )*(?:def|theorem|lemma|abbrev|structure) "+name+"(?=[\\s({:])","m"),m=rx.exec(ms);
 if(!m)throw Error("Missing declaration "+name);
 const start=m.index;
 const next=/^(?:(?:private |protected |noncomputable )*(?:def|theorem|lemma|abbrev|structure)\s|#print\b|namespace\b|end\b)/gm;
 next.lastIndex=start+m[0].length;const n=next.exec(ms);
 const segment=s.slice(start,n?n.index:s.length),visible=mask(segment).trimEnd();
 const declaration=segment.slice(0,visible.length).trimEnd();
 const kind=/^(?:private |protected |noncomputable )*(def|theorem|lemma|abbrev|structure)/.exec(declaration)[1];
 const assign=kind==="theorem"||kind==="lemma"?topToken(declaration,":= by"):topToken(declaration,":=");
 if(assign<0)throw Error("Missing selected assignment "+name);
 const header=declaration.slice(0,assign).trimEnd();
 const rest=header.replace(new RegExp("^(?:private |protected |noncomputable )*(?:def|theorem|lemma|abbrev|structure)\\s+"+name+"\\b"),"").trim();
 const colon=topToken(rest,":");if(colon<0)throw Error("Missing source result "+name);
 const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),body=declaration.slice(assign+2).trim();
 return {name,kind,declaration,header,binders,type,body,args:binderArgs(binders),offset:start};
}
function auditBlocks(s){
 const starts=[...mask(s).matchAll(/^example\b/gm)].map(m=>m.index);
 const qs=[...mask(s).matchAll(/^#print axioms\s+(\S+)[ \t]*$/gm)].map(m=>m[1]);
 if(starts.length!==qs.length)throw Error("Audit assertion/query count mismatch");
 return starts.map((start,k)=>{
  const next=k+1<starts.length?starts[k+1]:s.length;
  let segment=s.slice(start,next);
  const end=mask(segment).search(/^(?:#print\b|open\b|set_option\b|import\b|namespace\b|end\b)/m);
  if(end>=0)segment=segment.slice(0,end);
  const block=segment.trimEnd(),sep=topToken(block,":= by");
  if(sep<0)throw Error("Missing audit proof separator "+qs[k]);
  const head=block.slice(7,sep).trim(),colon=topToken(head,":");
  if(colon<0)throw Error("Missing audit type "+qs[k]);
  const binders=head.slice(0,colon).trim();
  return {query:qs[k],index:k,offset:start,block,binders,args:binderArgs(binders),type:head.slice(colon+1).trim(),proof:block.slice(sep+5).trim()};
 });
}
const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),residual=JSON.parse(I.RESIDUAL);
const author=JSON.parse(peerInputs.author_complete),receipt=JSON.parse(peerInputs.author_receipt);
const inputsByBlob=new Map();
for(const row of M.inputs){
 const id=H.ident(I[row.role]);
 for(const field of ["bytes","sha256","git_blob"])same("input."+row.role+"."+field,id[field],row.identity[field]);
 inputsByBlob.set(id.git_blob,I[row.role]);
}
for(const [label,body,id] of [["author_complete",peerInputs.author_complete,peerInputs.author_complete_identity],["author_receipt",peerInputs.author_receipt,peerInputs.author_receipt_identity]]){
 const got=H.ident(body);for(const field of ["bytes","sha256","git_blob"])same("custody."+label+"."+field,got[field],id[field]);
}
same("receipt.complete",receipt.complete,H.ident(peerInputs.author_complete));
same("receipt.source",receipt.selected.source,A.selected.source);
same("author.member_count",author.members.length,14);
for(const m of author.members){
 const id=H.ident(m.body);for(const field of ["bytes","sha256","git_blob"])same("member."+m.role+"."+field,id[field],m.identity[field]);
 if(I[m.role]!==undefined)same("member.input."+m.role,m.body,I[m.role]);
}
same("candidate.selected_blob",H.ident(I.SOURCE).git_blob,"2b0a706fb5ed16ed6e79b2d983ead41b676b7b27");
same("candidate.selected_bytes",H.ident(I.SOURCE).bytes,11002);
same("candidate.selected_sha256",H.ident(I.SOURCE).sha256,"c5fee0c5ca53f1aa089a95b383a5ec703dff09219b8512411d5165cd0c946cb9");
const ownNames=[...mask(I.SOURCE).matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_']+)/gm)].map(m=>m[1]);
same("candidate.declaration_names",ownNames,["Cell","zero_ordinary_cell","one_return_cells","phase_uv_return","cell_equal_outgoing_of_output_ne_nine","high_uv_ten_cells","ActualDirectFlatTenInput","ActualDirectFlatTenTransportData","direct_flat_ten_to_existing_exit"]);
same("candidate.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport","P196.Direct196Nongrowth.TwoEntryDirectFlatHighTransport","P196.Direct196Nongrowth.TwoEntryTenOneVariableTransport"]);
same("candidate.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
ok("candidate.no_unproved_axiom_or_runtime",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b|Nat\.find/.test(mask(I.SOURCE).replace(/^#print axioms.*$/gm,"")));
const ds=[...A.declarations,...A.used_contracts];
same("api.own_count",A.declarations.length,9);
same("api.used_count",A.used_contracts.length,50);
for(const d of ds){
 const owner=inputsByBlob.get(d.owner);
 ok("contract.owner."+d.qualified,typeof owner==="string");
 if(typeof owner!=="string")continue;
 const x=sourceDecl(owner,d.name);
 for(const field of ["kind","declaration","header","binders","type","body","args","offset"])same("contract."+d.qualified+"."+field,x[field],d[field]);
 same("contract."+d.qualified+".arity",x.args.length,d.arity);
}
const pub=auditBlocks(I.PUBLIC),full=auditBlocks(I.FULL),old=auditBlocks(I.PARENT_FULL),one=auditBlocks(I.VARIABLE_FULL);
const inventory=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("audit.public_inventory",inventory(pub),[3,38,2]);
same("audit.full_inventory",inventory(full),[373,3456,210]);
same("audit.inherited_inventory",inventory(old),[366,3350,206]);
same("audit.variable_inventory",inventory(one),[324,2817,181]);
const byQuery=new Map(full.map(b=>[b.query,b])),oldMap=new Map(old.map(b=>[b.query,b]));
same("audit.unique_queries",byQuery.size,373);
for(let k=0;k<old.length;k++){
 same("audit.inherited."+k+".query",full[k].query,old[k].query);
 same("audit.inherited."+k+".block",full[k].block,old[k].block);
 same("audit.inherited."+k+".args",full[k].args,old[k].args);
}
let common=0,added=0;
for(const b of one){
 if(oldMap.has(b.query)){common++;same("audit.variable_shared."+b.query,oldMap.get(b.query).block,b.block);}
 else{added++;same("audit.variable_added."+b.query,byQuery.get(b.query)?.block,b.block);}
}
same("audit.variable_shared_count",common,320);same("audit.variable_added_count",added,4);
for(const d of [...A.declarations.filter(x=>!x.header.startsWith("private ")),...A.used_contracts]){
 const b=byQuery.get(d.qualified);ok("audit.contract_exists."+d.qualified,!!b);if(!b)continue;
 const x=sourceDecl(inputsByBlob.get(d.owner),d.name);
 same("audit.binders."+d.qualified,norm(b.binders),norm(x.binders));
 same("audit.arguments."+d.qualified,b.args,x.args);
 const expected=x.kind==="theorem"?x.type:d.qualified+" "+x.args.join(" ")+(x.type==="Prop"?" ↔ ":" = ")+"("+x.body+")";
 same("audit.complete_type."+d.qualified,norm(b.type),norm(expected));
 if(x.kind==="theorem")same("audit.application."+d.qualified,b.proof.replace(/^exact @?/,""),d.qualified+" "+x.args.join(" "));
 else same("audit.body_proof."+d.qualified,b.proof,x.type==="Prop"?"exact Iff.rfl":"exact rfl");
 const before=I.FULL.slice(0,b.offset);
 ok("audit.owner_open."+d.qualified,before.includes("open "+d.namespace)||new RegExp("^open .*\\b"+d.namespace.replaceAll(".","\\.")+"(?:\\s|$)","m").test(before));
}
for(const b of pub){
 same("audit.own_public_full."+b.query,b.block,byQuery.get(b.query)?.block);
 ok("audit.own_namespace_before."+b.query,I.PUBLIC.slice(0,b.offset).includes("open Direct196Nongrowth.TwoEntryDirectFlatTenTransportCompleteness"));
}
same("audit.terminal_rfl_subset",full.filter(b=>/^(?:exact Iff\.rfl|exact rfl)$/.test(b.proof)).length,204);
same("audit.recursive_body_count",full.filter(b=>/^funext\b/.test(b.proof)).length,5);
same("audit.constructor_body_count",full.filter(b=>/^constructor\b/.test(b.proof)).length,1);
same("audit.body_total",204+5+1,210);
ok("audit.declared_carry_owner",I.FULL.includes("DecimalDigits.carry q =")&&!/\bFoldedDecimal\.carry\b/.test(mask(I.FULL)));
const qSource=[...I.SOURCE.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
same("audit.source_query_inventory",qSource,["ActualDirectFlatTenInput","ActualDirectFlatTenTransportData","direct_flat_ten_to_existing_exit"]);
same("inverse.empty_preimage",V.source.preimage.content,"");
same("inverse.source_postimage",V.source.postimage.content,I.SOURCE);
same("inverse.full_forward",V.audit.inverse.prefix+I.PARENT_FULL+V.audit.inverse.suffix,I.FULL);
same("inverse.full_reverse",I.FULL.slice(V.audit.inverse.prefix.length,I.FULL.length-V.audit.inverse.suffix.length),I.PARENT_FULL);
same("copies.count",A.copied_private.length,6);
for(const copy of A.copied_private){
 const own=sourceDecl(I.SOURCE,copy.name),donor=sourceDecl(inputsByBlob.get(copy.owner.git_blob),copy.name);
 same("copy."+copy.name+".complete",own.declaration,donor.declaration);
 same("copy."+copy.name+".recorded",own.declaration,copy.declaration);
 same("copy."+copy.name+".source_offset",own.offset,copy.selected_offset_utf16);
 same("copy."+copy.name+".donor_offset",donor.offset,copy.owner_offset_utf16);
 same("copy."+copy.name+".identity",H.ident(own.declaration),copy.identity);
}
const main=sourceDecl(I.SOURCE,"direct_flat_ten_to_existing_exit"),inDef=sourceDecl(I.SOURCE,"ActualDirectFlatTenInput"),outDef=sourceDecl(I.SOURCE,"ActualDirectFlatTenTransportData");
same("main.ordered_args",main.args,["W","P","q","h","p","g","u","v","i","j","ctx","hu","hv","cu","cv","uv","vq","supplied"]);
ok("main.input_retained",outDef.body.startsWith("ActualDirectFlatTenInput W P q h p g u v i j ∧")&&main.body.includes("have retained := supplied")&&main.body.includes("refine ⟨retained, ?_⟩"));
const fragments=[
 ["true_uv","have actualUV := cells.2.2.1"],
 ["u_cell","(carry u (i + 1)) (carry u (W - (i + 1))) := actualUV.1"],
 ["v_cell","(carry v (i + 1)) (carry v (W - (i + 1))) := actualUV.2.1"],
 ["actual_a","have aBound : carry u i ≤ 1 := uc.2.1"],
 ["actual_b","have bBound : carry v i ≤ 1 := vc.2.1"],
 ["actual_m","have mBound : carry u (W - i) ≤ 1 := uc.2.2.1"],
 ["actual_n","have nBound : carry v (W - i) ≤ 1 := vc.2.2.1"],
 ["q_quotients","rw [ten] at qLow qReflected"],
 ["q_ordinary","have qOut : carry q (i + 1) = 1 := by omega"],
 ["q_reflected","have qBack : carry q (W - i) = 1 := by omega"],
 ["gnine","have gNine : g i = 9 := growing.1.1.1"],
 ["glow","have exitSmall : g j ≤ 4 := exited.1.1.1"],
 ["v_split","by_cases vZero : carry v i = 0"],
 ["u_split","by_cases uZero : carry u i = 0"],
 ["one_retention","Or.inl ⟨vZero, state, transported.1, transported.2⟩"],
 ["old_retention","Or.inr (Or.inl ⟨vOne, uZero, transported.1, transported.2⟩)"],
 ["high_retention","Or.inr (Or.inr ⟨vOne, uOne, state, transported.1, transported.2⟩)"]
];
for(const [name,fragment]of fragments)ok("main."+name,main.body.includes(fragment));
ok("main.strict_before_first_transport",main.body.indexOf("have later : i < j")<main.body.indexOf("have transported :="));
for(const b of S.branches){
 ok("main.same_call."+b.tag,norm(main.body).includes(norm(b.call)));
 const name=b.call.split(" ")[0];
 same("main.once."+name,(mask(main.body).match(new RegExp("\\b"+name+"\\b","g"))||[]).length,1);
 ok("supply.exact_state."+b.tag,A.used_contracts.some(d=>d.declaration===b.state));
 ok("supply.exact_consumer."+b.tag,A.used_contracts.some(d=>d.header===b.consumer));
}
for(const b of S.public_contracts){
 const x=sourceDecl(I.SOURCE,b.name);
 same("supply."+b.name+".binders",x.binders,b.binders);
 same("supply."+b.name+".arguments",x.args,b.args);
 same("supply."+b.name+".type",x.type,b.type);
}
same("residual.entry",residual.entry_contract,inDef.declaration);
same("residual.endpoint",residual.dispatcher_header,main.header);
same("residual.no_cycle_claim",residual.complete_cycle_claim,false);
same("receipt.source_still_literal",receipt.selected.source,H.ident(I.SOURCE));
same("receipt.public_still_literal",receipt.selected.public,H.ident(I.PUBLIC));
same("receipt.full_still_literal",receipt.selected.full,H.ident(I.FULL));
const failed=out.filter(x=>!x.pass);
return {schema:"P196.Agent295.FLAT_Q10_INDEPENDENT_CHECKS.v1",status:failed.length?"INDEPENDENT_CHECK_FINDING":"PASS_SOURCE_API_DATA_ONLY_UNCOMPILED",source:H.ident(I.SOURCE),public_inventory:inventory(pub),full_inventory:inventory(full),body_count:{terminal_rfl:204,recursive:5,constructor:1,total:210},total:out.length,passed:out.length-failed.length,failed,checks:out,execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};