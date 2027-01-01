return function(B,M){
"use strict";
const H=Function(B["58836c0d968a29d2422532fc3d87d75da94588c2"])(),Z=JSON.parse(B["1ec2fae739b73decb109f9881a90dce657ecb645"]),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),P=Function(B["ee957a31dab15c6531688033c4309525b19ccf26"])();
const checks=[],eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass,...(pass?{}:{actual:a,expected:b})});},ok=(id,pass)=>checks.push({id,pass:!!pass});
const S=pin=>{if(typeof B[pin]!=="string")throw Error("Missing exact input "+pin);return B[pin];},J=pin=>JSON.parse(S(pin));
const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim(),clean=s=>typeof s==="string"?s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd():s;
function outer(s){s=norm(s);while(s.startsWith("(")&&s.endsWith(")")){let d=0,whole=true;for(let n=0;n<s.length;n++){if(s[n]==="(")d++;if(s[n]===")")d--;if(d===0&&n<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function fields(s){s=outer(s);let depth=0,start=0,out=[];for(let n=0;n<s.length;n++){if("([{⟨".includes(s[n]))depth++;else if(")]}⟩".includes(s[n]))depth--;else if(s[n]==="∧"&&depth===0){out.push(s.slice(start,n).trim());start=n+1;}}out.push(s.slice(start).trim());return out;}
const has=(id,s,p)=>ok(id,norm(s).includes(norm(p)));
function ordered(id,s,parts){let at=-1;for(let n=0;n<parts.length;n++){const next=s.indexOf(parts[n],at+1);ok(id+"."+n,next>at);at=next;}}
function literalChange(id,body,before,after){const at=body.indexOf(before);ok(id+".present",at>=0);eq(id+".unique",body.indexOf(before,at+1),-1);if(at<0)return body;const out=body.slice(0,at)+after+body.slice(at+before.length);eq(id+".reverse",out.slice(0,at)+before+out.slice(at+after.length),body);return out;}
for(const x of M.inputs){const actual=H.ident(S(x.identity.git_blob));for(const k of["bytes","sha256","git_blob"])eq("input."+x.role+"."+x.identity.git_blob+"."+k,actual[k],x.identity[k]);}
eq("inputs.unique",new Set(M.inputs.map(x=>x.identity.git_blob)).size,M.inputs.length);


const PRODUCER="3b451510b170474e6fd983db53ddf0ad3c90f6ed",CONSUMER="842c0241085c30703461807b0350bdc57cdfc0d2";
const A=J("c5dcc5d0330a41c4fb973d735f1de9d97d0eafc2"),C=J("ce156700d5e977789e348d4f228abb6dac3306c2"),V=J("9be12df401aafcbc7510f20eacbd92d8a99815e8"),CV=J("4f09596cb7417c6b5cb58beb8a1419de8acf8e53");
const entries=[];for(const[tag,api]of[["producer",A],["consumer",C]]){for(const kind of["own_declarations","supplied_and_used_contracts"])for(const d of api[kind])entries.push({role:tag+"."+kind,contract:d});if(api.adapted_prefix_donor)entries.push({role:tag+".adapted_prefix_donor",contract:api.adapted_prefix_donor});}
const unique=new Map();for(const x of entries){const d=x.contract,key=d.owner+"|"+d.qualified;if(unique.has(key)){const old=unique.get(key);for(const k of["header","binders","type","args","body","declaration","offset"])eq("contract.shared."+x.role+"."+d.name+"."+k,d[k],old[k]);old.roles.push(x.role);}else unique.set(key,{...d,roles:[x.role]});}
const contracts=[...unique.values()],ao=Object.fromEntries(A.own_declarations.map(d=>[d.name,d])),co=Object.fromEntries(C.own_declarations.map(d=>[d.name,d])),byName=Object.fromEntries(contracts.map(d=>[d.name,d]));
eq("contracts.roles",entries.length,47);eq("contracts.distinct",contracts.length,29);eq("contracts.owners",new Set(contracts.map(d=>d.owner)).size,10);
for(let n=0;n<contracts.length;n++){const d=contracts[n],got=E.apiDecl(S(d.owner),d.name,d.owner);got.body=clean(got.body);got.declaration=clean(got.declaration);for(const key of["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq("contract."+n+"."+key,got[key],d[key]);}
for(const[tag,pin,api,module]of[["producer",PRODUCER,A,"P196.Direct196Nongrowth.TwoEntryEarlierQOneTwelveConsumer"],["consumer",CONSUMER,C,"P196.Direct196Nongrowth.TwoEntryEarlierQOneActualFlat"]]){
eq(tag+".selected",api.selected.source,H.ident(S(pin)));
eq(tag+".imports",[...S(pin).matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]);
eq(tag+".options",[...S(pin).matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
eq(tag+".declarations",[...R.maskLeanPreservingLength(S(pin)).matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1]),api.own_declarations.map(d=>d.name));
ok(tag+".no_escape",!/\b(?:sorry|admit|axiom|by_contra|native_decide|unsafe|Mathlib|implemented_by|interval_cases|fin_cases|decide)\b|\bNat\.find\b/.test(R.maskLeanPreservingLength(S(pin))));
}
has("producer.direct_owner",S("7756e8942009f3180c6a12086880ef664666848a"),"namespace Direct196Nongrowth.TwoEntryEarlierQOneTwelveConsumer");
has("consumer.direct_owner",S(PRODUCER),"namespace Direct196Nongrowth.TwoEntryEarlierQOneActualFlat");

function counts(bs){return{assertions:bs.length,arguments:bs.reduce((n,b)=>n+b.args.length,0),complete_bodies:bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length,terminal_rfl:bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl)$/.test(b.proof)).length,recursive:bs.filter(b=>/^funext\b/.test(b.proof)).length,constructor:bs.filter(b=>/^constructor\b/.test(b.proof)).length};}
const parent=P.blocks(S("4c50627ecf4e3c52628a49b4f8269f3075c7df9c"));
eq("audit.closed_parent.counts",counts(parent),{assertions:460,arguments:4652,complete_bodies:265,terminal_rfl:259,recursive:5,constructor:1});
function audit(d,b,id){ok(id+".present",!!b);if(!b)return;eq(id+".args",b.args,d.args);eq(id+".binders",norm(b.binders),norm(d.binders));ok(id+".namespace",b.opens.includes(d.namespace));
if(d.qualified==="DecimalDigits.carry"){eq(id+".type",norm(b.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");eq(id+".proof",norm(b.proof),"funext n cases n <;> rfl");}
else if(d.kind==="theorem"){eq(id+".type",norm(b.type),norm(d.type));eq(id+".application",norm(b.proof),norm("exact "+d.qualified+" "+d.args.join(" ")));}
else{const op=d.type==="Prop"?"↔":"=",at=b.type.indexOf(op);ok(id+".operator",at>=0);eq(id+".lhs",norm(b.type.slice(0,at)),norm(d.qualified+" "+d.args.join(" ")));eq(id+".definition",outer(b.type.slice(at+op.length)),outer(d.body));eq(id+".proof",norm(b.proof),d.type==="Prop"?"exact Iff.rfl":"exact rfl");}}


let previous=parent;const stageAudits=[];
for(const[tag,api,publicPin,fullPin,expectedPub,expectedFull]of[
["producer",A,"e99edd0d821cb246cd29b8cd40be309a226d07bf","35612ca94439b118722416f7affc8cdb8c569bf1",{assertions:1,arguments:20,complete_bodies:0,terminal_rfl:0,recursive:0,constructor:0},{assertions:461,arguments:4672,complete_bodies:265,terminal_rfl:259,recursive:5,constructor:1}],
["consumer",C,"809a359a96d5283a8e40849f3e35b11d1e2c23e7","e6fd9c3c40a8a27f80502e33943c984bf59e51c5",{assertions:2,arguments:28,complete_bodies:1,terminal_rfl:1,recursive:0,constructor:0},{assertions:463,arguments:4700,complete_bodies:266,terminal_rfl:260,recursive:5,constructor:1}]]){
const pub=P.blocks(S(publicPin)),full=P.blocks(S(fullPin)),fm=new Map(full.map(b=>[b.query,b])),ds=api.own_declarations.filter(d=>!d.header.startsWith("private "));
eq(tag+".public.counts",counts(pub),expectedPub);eq(tag+".full.counts",counts(full),expectedFull);eq(tag+".full.unique",fm.size,full.length);
for(const[key,pin,bs]of[["public",publicPin,pub],["full",fullPin,full]])eq(tag+"."+key+".query_order",[...S(pin).matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),bs.map(b=>b.query));
for(let n=0;n<previous.length;n++)eq(tag+".inherited.literal."+n,full[n].block,previous[n].block);
for(let n=0;n<ds.length;n++){audit(ds[n],pub[n],tag+".public."+ds[n].name);eq(tag+".appended.literal."+n,full[previous.length+n].block,pub[n].block);}
for(const d of api.supplied_and_used_contracts)audit(d,fm.get(d.qualified),tag+".used."+d.qualified);
ok(tag+".carry_declared_owner",!/\bFoldedDecimal\.carry\b/.test(S(fullPin)));
stageAudits.push({stage:tag,public:counts(pub),full:counts(full)});previous=full;
}
const carry=byName.carry;eq("carry.owner",carry.namespace,"DecimalDigits");eq("carry.full_span",S(carry.owner).slice(carry.offset,carry.offset+carry.declaration.length),carry.declaration);

function indexed(id,text,steps){let result=text;for(let n=0;n<steps.length;n++){const x=steps[n],before=result;eq(id+"."+n+".before_identity",H.ident(before),x.before_identity);eq(id+"."+n+".unit",x.offset_unit,"UTF16_CODE_UNITS");const occurrences=[];let at=0;while((at=before.indexOf(x.before,at))>=0){occurrences.push(at);at+=x.before.length;}
eq(id+"."+n+".occurrences",occurrences,x.spans.map(s=>s.before_offset));
let next=before;for(let t=x.spans.length-1;t>=0;t--){const span=x.spans[t];eq(id+"."+n+"."+t+".old",next.slice(span.before_offset,span.before_offset+x.before.length),x.before);next=next.slice(0,span.before_offset)+x.after+next.slice(span.before_offset+x.before.length);}
for(let t=0;t<x.spans.length;t++){const span=x.spans[t];eq(id+"."+n+"."+t+".shift",span.after_offset,span.before_offset+t*(x.after.length-x.before.length));eq(id+"."+n+"."+t+".new",next.slice(span.after_offset,span.after_offset+x.after.length),x.after);}
eq(id+"."+n+".after_identity",H.ident(next),x.after_identity);
let reverse=next;for(let t=x.spans.length-1;t>=0;t--){const span=x.spans[t];reverse=reverse.slice(0,span.after_offset)+x.before+reverse.slice(span.after_offset+x.after.length);}
eq(id+"."+n+".reverse",reverse,before);result=next;}return result;}


const main=ao.earlier_q_one_actual_flat,previousMain=byName.earlier_q_one_not_after_twelve,nextMain=co.earlier_q_one_previous_ports;
eq("producer.original20.binders",main.binders,previousMain.binders);
eq("producer.original20.args",main.args,previousMain.args);
eq("producer.parent.first",outer(fields(main.type)[0]),outer(previousMain.type));
eq("consumer.original20.binders",nextMain.binders,main.binders);
eq("consumer.original20.args",nextMain.args,main.args);
eq("consumer.parent.first",outer(fields(nextMain.type)[0]),outer(main.type));
eq("producer.inverse.parent_type",V.source.literal_parent_type,previousMain.type);
eq("producer.inverse.parent_binders",V.source.literal_parent_binders,previousMain.binders);
for(const[tag,inv,pin,api]of[["producer",V,PRODUCER,A],["consumer",CV,CONSUMER,C]]){
const src=inv.source;eq(tag+".inverse.selected",src.selected,H.ident(S(pin)));eq(tag+".inverse.base",src.base,H.ident(S(src.base.git_blob)));eq(tag+".inverse.template_identity",H.ident(src.template),src.template_identity);
let forward=src.template;
for(let n=0;n<src.copies.length;n++){const x=src.copies[n],owner=x.owner.git_blob,d=E.apiDecl(S(owner),x.name,owner);eq(tag+".copy."+n+".owner",H.ident(S(owner)),x.owner);eq(tag+".copy."+n+".identity",H.ident(x.declaration),x.identity);eq(tag+".copy."+n+".literal",clean(d.declaration),x.declaration);eq(tag+".copy."+n+".selected",clean(E.apiDecl(S(pin),x.name,pin).declaration),x.declaration);forward=literalChange(tag+".copy."+n+".construct",forward,x.placeholder,x.declaration);}
if(src.extraction){const x=src.extraction,d=A.adapted_prefix_donor;eq("producer.extraction.owner",H.ident(S(x.donor_owner.git_blob)),x.donor_owner);eq("producer.extraction.donor",H.ident(d.declaration),x.donor_declaration_identity);eq("producer.extraction.slice",d.declaration.slice(x.start_offset,x.stop_offset),x.original);eq("producer.extraction.unit",x.offset_unit,"UTF16_CODE_UNITS");eq("producer.extraction.original_id",H.ident(x.original),x.original_identity);eq("producer.extraction.selected_id",H.ident(x.selected),x.selected_identity);eq("producer.extraction.steps",x.steps.length,6);eq("producer.extraction.occurrences",x.steps.reduce((n,s)=>n+s.spans.length,0),8);
const selected=indexed("producer.extraction",x.original,x.steps);eq("producer.extraction.result",selected,x.selected);forward=literalChange("producer.extraction.construct",forward,x.placeholder,selected);eq("producer.new_tail.identity",H.ident(src.new_proof_tail),src.new_proof_tail_identity);has("producer.new_tail.actual",ao.actual_earlier_q3_impossible.declaration,src.new_proof_tail);}
if(src.parent_contract){for(const key of["header","binders","type","args","body","declaration","owner","offset"])eq("consumer.inverse.parent."+key,src.parent_contract[key],main[key]);forward=literalChange("consumer.parent.construct",forward,src.parent_placeholder,main.type);}
eq(tag+".inverse.forward",forward,S(pin));
let reverse=S(pin);if(src.parent_contract)reverse=literalChange("consumer.parent.deconstruct",reverse,main.type,src.parent_placeholder);if(src.extraction)reverse=literalChange("producer.prefix.deconstruct",reverse,src.extraction.selected,src.extraction.placeholder);
for(let n=src.copies.length-1;n>=0;n--)reverse=literalChange(tag+".copy."+n+".deconstruct",reverse,src.copies[n].declaration,src.copies[n].placeholder);
eq(tag+".inverse.reverse",reverse,src.template);
eq(tag+".inverse.forward_claim",src.whole_forward_exact,true);eq(tag+".inverse.reverse_claim",src.whole_reverse_exact,true);
let generator=S(inv.generator_reuse.owner.git_blob);for(let n=0;n<inv.generator_reuse.spans.length;n++){const x=inv.generator_reuse.spans[n];generator=literalChange(tag+".generator.delta."+n,generator,x.before,x.after);}eq(tag+".generator.literal",generator,S(inv.audits.generator.git_blob));eq(tag+".generator.owner",H.ident(S(inv.generator_reuse.owner.git_blob)),inv.generator_reuse.owner);
const generated=Function(S(inv.audits.generator.git_blob)+";return generate;")()({helper:S("7b7f9e41d49ca38178671ffe932442f2ed7db15c"),parser_carrier:S("ba8068d50b24f06283e11e07ac3be9cef34e2255"),source:S(pin),parent_full:S(inv.audits.parent.git_blob)});
eq(tag+".generator.public",generated.publicBody,S(api.selected.public_audit.git_blob));eq(tag+".generator.full",generated.fullBody,S(api.selected.full_audit.git_blob));eq(tag+".generator.section",generated.section,inv.audits.section);eq(tag+".generator.section_identity",H.ident(generated.section),inv.audits.section_identity);eq(tag+".generator.public_counts",generated.public_counts,api.counts.public);eq(tag+".generator.full_counts",generated.full_counts,api.counts.full);
}


const authorReplays=[];
for(const[tag,completePin,receiptPin,checkerPin,inputPin,reportPin,total]of[
["producer","d451bf20a8846f5e3eb0ed739dabb51c1cd2168b","741f5125ab126fe5fd149468d8d430bf7e994a30","1724dbbeff89b7dc1fc3aaf74816bbbeed6e49f4","56f61e2b7778cbca2c92d2ac96962dd10acbbb42","8d01c5f93880e9a652c5cab687bdfd117e6d9293",3348],
["consumer","a73de5ff08581645175361f095732e433238815d","435d35ce7790640e2533bc3dad7e7c34000c605f","65c5155d7f63a4244231f21278f8ad50ecd1b3e3","97567e51d4654d8d3e46d4a86c20392dabd45c77","5c3e917afa2e16d35b5f8d41b4883a31b195b2aa",3309]]){
const complete=J(completePin),receipt=J(receiptPin),manifest=J(inputPin),api=tag==="producer"?A:C;
eq(tag+".complete.count",complete.members.length,16);eq(tag+".complete.declared_count",complete.member_count,16);eq(tag+".receipt.complete",receipt.complete,H.ident(S(completePin)));for(const key of Object.keys(api.selected))eq(tag+".complete.selected."+key,complete.selected[key],api.selected[key]);
for(let n=0;n<complete.members.length;n++){const x=complete.members[n];eq(tag+".member."+n+".identity",H.ident(x.body),x.identity);eq(tag+".member."+n+".remote",S(x.identity.git_blob),x.body);}
eq(tag+".complete.pending_history",complete.independent_review,"PENDING_ROOT_ROUTING");
for(const key of["native","host","provider","ref","enumeration"]){ok(tag+".complete."+key+".present",Object.prototype.hasOwnProperty.call(complete,key));eq(tag+".complete."+key,complete[key],0);}
const input=Object.fromEntries(manifest.inputs.map(x=>[x.key,S(x.identity.git_blob)]));
const got=Function(S(checkerPin)+";return check;")()(input,manifest),saved=J(reportPin);
eq(tag+".author.reproduced",JSON.stringify(got,null,2)+"\n",S(reportPin));eq(tag+".author.total",got.total,total);eq(tag+".author.passed",got.passed,total);eq(tag+".author.failed",got.failed,0);eq(tag+".author.failures",got.failures,[]);
authorReplays.push({stage:tag,checker:checkerPin,inputs:inputPin,report:reportPin,total,byte_exact:JSON.stringify(got,null,2)+"\n"===S(reportPin)});
}
const closed=J("8d8291821dfdc06fc58fede3c92a04bf46694e37"),closedReceipt=J("681457f5a1c6c48513e844c1a7619cc0e76ae97c");
eq("closed.shared.records",closed.records.length,13);eq("closed.shared.receipt",closedReceipt.complete,H.ident(S("8d8291821dfdc06fc58fede3c92a04bf46694e37")));
for(let n=0;n<closed.records.length;n++){const x=closed.records[n];eq("closed.shared.member."+n+".identity",H.ident(x.body),x.identity);eq("closed.shared.member."+n+".remote",S(x.identity.git_blob),x.body);}
for(const[pin,source]of[["826e8ad82d9243b153b7827e5ec955494eb5312c","51f0368768c13bf6b2665197cc4780dae1df26d7"],["45a258a7af33ef435dbe91821da8d33ca04a70a7","7756e8942009f3180c6a12086880ef664666848a"]]){const d=J(pin);eq("closed."+source+".selected",d.selected.source.git_blob,source);eq("closed."+source+".status",d.status,source==="51f0368768c13bf6b2665197cc4780dae1df26d7"?"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED_AFTER_METADATA_CORRECTION":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");}
const correction=J("41fb646d28055387f7b8e06cfc2684df1710ba30"),cr=J("2f07df2056fd91ebb9ca6c1be4135aa2d4405534"),cm=correction.members||correction.records;
eq("closed.q4.receipt",cr.complete,H.ident(S("41fb646d28055387f7b8e06cfc2684df1710ba30")));eq("closed.q4.members",cm.length,6);
for(let n=0;n<cm.length;n++){const x=cm[n];eq("closed.q4."+n+".identity",H.ident(x.body),x.identity);eq("closed.q4."+n+".remote",S(x.identity.git_blob),x.body);}
const history=J("6bcce33c90887cda5b406079edbc3c4051fec6e9"),ph=J("7805d4fc4386fbcdf4611e69193972b0fe20fcba");
eq("consumer.false_shortcut.disposition",history.proposal.disposition,"WITHDRAWN_FALSE_SCALAR_BOUND");eq("consumer.false_shortcut.fixed_examples",history.proposal.counterprofiles,[{R:5,U:11,ordinary:0,reflected:0,outgoing:0,inner:1},{R:6,U:13,ordinary:0,reflected:0,outgoing:0,inner:1}]);
eq("consumer.original_pending",history.parent_peer,"PENDING_AT_CONSTRUCTION");eq("consumer.no_source_revision",history.source_changes_after_publication,0);eq("consumer.no_audit_revision",history.audit_changes,0);
eq("producer.original_runtime_loss",ph.runtime_reset.event,"FUNCTIONS_RUNTIME_REPLACED");eq("producer.unknown_interrupted_publication",ph.runtime_reset.interrupted_support_publication,"UNKNOWN_AFTER_RESET");eq("producer.no_source_revision",ph.source_changes_after_publication,0);eq("producer.no_audit_revision",ph.audit_changes,0);


const pb=ao.actual_earlier_q3_impossible.body,cb=co.actual_q_eight_seventeen_predecessor.body;
const expectedArgs=["L","W","P","a","r","u","v","q","h","p","g","k","n","system","before","inside","qOne","qEight","flat","actual"];
eq("producer.public.ordered20",main.args,expectedArgs);eq("consumer.public.ordered20",nextMain.args,expectedArgs);
eq("producer.public.whole_parent_call",(main.body.match(/\bearlier_q_one_not_after_twelve\b/g)||[]).length,1);
eq("producer.public.q3_call",(main.body.match(/\bactual_earlier_q3_impossible\b/g)||[]).length,1);
eq("consumer.public.whole_parent_call",(nextMain.body.match(/\bearlier_q_one_actual_flat\b/g)||[]).length,1);
eq("consumer.public.local_call",(nextMain.body.match(/\bactual_q_eight_seventeen_predecessor\b/g)||[]).length,1);
has("producer.private.exact_guard",ao.actual_earlier_q3_impossible.binders,"(qThree : q (w - 1) = 3)");
eq("producer.private.result",ao.actual_earlier_q3_impossible.type,"False");
eq("consumer.private.arity",co.actual_q_eight_seventeen_predecessor.arity,15);
has("consumer.private.complete_modes",co.actual_q_eight_seventeen_predecessor.binders,"(qModes : q (w - 1) = 8 ∨ q (w - 1) = 17)");
ordered("producer.room_before_cells",pb,["rcases actual with","wFive, room","have nNext","have atN := before (w - 4)","have atD := before (w - 5)","have uN := actual_ng_cell"]);
ordered("producer.growing_and_prior_quotient",pb,["have aNEmitted := actual_growing_eq","have aDQuot := folded_carry_transition","have aDPorts","have aDEmitted := actual_growing_eq","have aEQuot := folded_carry_transition","have rDBound"]);
has("producer.earlier_R_bound",pb,"r (w - 2) + carry a (w - 1) ≤ 12 + carry a (w - 2) ∧ r (w - 2) ≤ 13");
has("producer.true_growing_outer",ao.actual_growing_eq.type,"10 * (carry a (i + 1) + carry a (L - (i - 1)))");
has("producer.true_reflected_quotient",ao.actual_ng_cell.body,"tr.1, tr.2, eq");
has("producer.current_H4",pb,"h (w) = 4 ∧ p (w) = 9");
has("producer.q_zero_cuts",pb,"carry q (w) = 0 ∧ carry q (W - (w - 1)) = 0");
has("producer.HP_two_four_retained",pb,"h (w - 1) = 2 ∧ p (w - 1) = 4");
has("producer.HP_four_nine_retained",pb,"h (w - 1) = 4 ∧ p (w - 1) = 9");
ordered("producer.HP_two_excluded_after_Q_quotient",pb,["have qDQuot := folded_carry_transition","have hpNFour","rcases hpN with two | four","rw [two.1] at qNEmitted"]);
has("producer.Qd_both_modes",pb,"q (w - 2) = 1 ∨ q (w - 2) = 10");
has("producer.Qe_both_modes",pb,"q (w - 3) = 8 ∨ q (w - 3) = 17");
has("producer.q1_UVR",pb,"q (w - 2) = 1 ∧ u (w - 2) = 4 ∧ v (w - 2) = 10");
has("producer.q10_UVR",pb,"q (w - 2) = 10 ∧ u (w - 2) = 7 ∧ v (w - 2) = 15");
has("producer.q1_r12",pb,"r (w - 2) = 12 ∧ carry r (w - 2) = 0");
has("producer.q10_r13",pb,"r (w - 2) = 13 ∧ carry r (w - 2) = 1");
has("producer.HP_d_nine",pb,"h (w - 2) = 9 ∧ p (w - 2) = 9");
ordered("producer.final_prior_room",pb,["have ePrevious : w - 3 - 1 = w - 4","have zNext : w - 4 + 1 = w - 3","have zPositive : 0 < w - 4","have aZQuot := folded_carry_transition","have aEEmitted := actual_growing_eq","rcases dProfiles with one | ten"]);
has("producer.q1_actual_prior",pb,"u (w - 3) = 16 ∧ v (w - 3) = 13 ∧ r (w - 3) = 7");
has("producer.q1_A9_mode",pb,"a (w - 3) = 9 ∧ carry a (w - 2) = 0 ∧ carry a (w - 1) = 0 ∧ carry a (w - 3) = 0 ∧ carry a (L - (w - 3)) = 0");
has("producer.q1_A18_mode",pb,"a (w - 3) = 18 ∧ carry a (w - 2) = 1 ∧ carry a (L - (w - 3)) = 1");
has("producer.q1_A9_R_lower",pb,"have lowerR : 9 ≤ r (w - 3)");
has("producer.q1_A18_R_lower",pb,"have lowerR : 8 ≤ r (w - 3)");
has("producer.q10_actual8_R10",pb,"q (w - 3) = 8 ∧ u (w - 3) = 1 ∧ v (w - 3) = 3 ∧ r (w - 3) = 10");
has("producer.q10_actual17_R11",pb,"q (w - 3) = 17 ∧ u (w - 3) = 4 ∧ v (w - 3) = 8 ∧ r (w - 3) = 11");
has("producer.q10_R_upper",pb,"have rEUpper : r (w - 3) ≤ 9");
has("producer.public_full_flat_only_after_exceptions",main.body,"exact False.elim (retained.2.2 twelve)");
ordered("consumer.room_before_maps",cb,["rcases actual with","wFive, room","have nNext","have uN := actual_ng_cell","have vN := actual_ng_cell","have rN := actual_ng_cell"]);
has("consumer.true_A_growing",cb,"rw [nNext, nPrevious, mapA (w - 1) (by omega), aPreviousW, aPreviousBackW] at aNEmitted");
has("consumer.true_A_reflected",cb,"rw [dNext, dAReflected, aPreviousBackW] at aDQuot");
const pp=co.EarlierQOnePredecessorAt.body;
for(const[id,term]of[
["Uin","carry u (w - 1) = 1"],["Uback","carry u (W - (w - 1)) = 1"],["Vback","carry v (W - (w - 1)) = 0"],
["Rin","carry r (w - 1) = 0"],["Rback","carry r (W - (w - 1)) = 0"],["Abit","carry a (w - 1) ≤ 1"],["Apaired","carry a (L - (w - 2)) = carry a (w - 1)"],
["eight","q (w - 1) = 8 ∧ v (w - 1) = 4 ∧ carry v (w - 1) = 0 ∧ u (w - 1) = 11 ∧ r (w - 1) = 5 ∧ a (w - 2) = 4 + 9 * carry a (w - 1)"],
["seventeen","q (w - 1) = 17 ∧ v (w - 1) = 8 ∧ carry v (w - 1) = 1 ∧ u (w - 1) = 13 ∧ r (w - 1) = 6 ∧ a (w - 2) = 5 + 9 * carry a (w - 1)"]])has("consumer.predicate."+id,pp,term);
eq("consumer.predicate.actual_bits_no_existential",/\b(?:∃|Exists)\b/.test(pp),false);
ok("consumer.no_false_U_upper",!/\bu \(w - 1\) ≤ 9/.test(R.maskLeanPreservingLength(S(CONSUMER))));
const ids=checks.map(x=>x.id);eq("checks.unique_ids",new Set(ids).size,ids.length);
const failed=checks.filter(x=>!x.pass);
return{schema:"p196.independent_q3_predecessor.check_report.v1",status:failed.length?"SOURCE_DATA_CHECK_FAILURE":"SOURCE_DATA_CHECKS_PASS_UNCOMPILED",selected_sources:[H.ident(S(PRODUCER)),H.ident(S(CONSUMER))],total:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,checks,contracts:{distinct:contracts.length,roles:entries.length,owners:new Set(contracts.map(d=>d.owner)).size},audits:stageAudits,author_reproductions:authorReplays,native:0,host:0,provider:0,ref:0,branch:0,enumeration:0};
}
