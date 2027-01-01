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
for(const x of M.inputs){const actual=H.ident(S(x.identity.git_blob));for(const k of["bytes","sha256","git_blob"])eq("input."+x.role+"."+k,actual[k],x.identity[k]);}
eq("inputs.unique",new Set(M.inputs.map(x=>x.identity.git_blob)).size,M.inputs.length);
const PORT="51f0368768c13bf6b2665197cc4780dae1df26d7",CONSUMER="7756e8942009f3180c6a12086880ef664666848a";
const A=J("b2563e568749c77290da71d3e6797ed63ff9867b"),C=J("610747a2494dbfca94b8e42933165d936cf0ee5a"),V=J("d2ceea6f2883c996c693a15265623eb02110736a"),CV=J("ca0484e709c23109f8ac8440c6231064996e468e");
const entries=[];function add(role,d){if(d&&d.declaration&&d.owner)entries.push({role,contract:d});}
for(const [prefix,api] of[["port",A],["consumer",C]])for(const k of["own_declarations","supplied_and_used_contracts","assessment_only_contracts","extracted_donor_contracts"])for(const d of api[k]||[])add(prefix+"."+k,d);
add("port.original_private_core",A.original_proof_owner.private_core);
for(const[k,d]of Object.entries(C.caller_contract_map))add("consumer.caller."+k,d);
const unique=new Map();
for(const e of entries){const d=e.contract,key=d.owner+"|"+d.qualified;if(unique.has(key)){const previous=unique.get(key);for(const k of["header","binders","type","args","body","declaration","owner","offset"])eq("contract.shared."+e.role+"."+d.name+"."+k,d[k],previous[k]);previous.roles.push(e.role);}else unique.set(key,{...d,roles:[e.role]});}
const contracts=[...unique.values()];
eq("contracts.entries",entries.length,50);eq("contracts.distinct",contracts.length,38);eq("contracts.owners",new Set(contracts.map(x=>x.owner)).size,18);
for(let n=0;n<contracts.length;n++){const d=contracts[n],got=E.apiDecl(S(d.owner),d.name,d.owner);got.body=clean(got.body);got.declaration=clean(got.declaration);for(const k of["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq("contract."+n+"."+k,got[k],d[k]);}
const ao=Object.fromEntries(A.own_declarations.map(d=>[d.name,d])),co=Object.fromEntries(C.own_declarations.map(d=>[d.name,d]));
const byName=Object.fromEntries(contracts.map(d=>[d.name,d]));
eq("port.own",A.own_declarations.length,2);eq("consumer.own",C.own_declarations.length,6);
eq("port.used",A.supplied_and_used_contracts.length,16);eq("consumer.used",C.supplied_and_used_contracts.length,16);
for(const[tag,pin,api,imports]of[
["port",PORT,A,["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineU11TwelveExclusion"]],
["consumer",CONSUMER,C,["P196.Direct196Nongrowth.TwoEntryEarlierQOnePortTransport"]]]){
eq(tag+".selected_source",api.selected.source,H.ident(S(pin)));
eq(tag+".imports",[...S(pin).matchAll(/^import (.+)$/gm)].map(x=>x[1]),imports);
eq(tag+".options",[...S(pin).matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false"]);
eq(tag+".inventory",[...R.maskLeanPreservingLength(S(pin)).matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(x=>x[1]),api.own_declarations.map(x=>x.name));
ok(tag+".no_escape",!/\b(?:sorry|admit|axiom|by_contra|native_decide|unsafe|Mathlib|implemented_by|interval_cases|fin_cases)\b|\bNat\.find\b/.test(R.maskLeanPreservingLength(S(pin))));
ok(tag+".no_enumeration",!/\bdecide\b/.test(R.maskLeanPreservingLength(S(pin))));
}
has("port.direct_import_owner",S("dc2f86b6f00bf7b20a260f93f59e32c969e519dc"),"namespace Direct196Nongrowth.TwoEntryDirectFlatHighNineU11TwelveExclusion");
has("consumer.direct_import_owner",S(PORT),"namespace Direct196Nongrowth.TwoEntryEarlierQOnePortTransport");
function counts(bs){return{assertions:bs.length,arguments:bs.reduce((n,b)=>n+b.args.length,0),complete_bodies:bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length,terminal_rfl:bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl)$/.test(b.proof)).length,recursive:bs.filter(b=>/^funext\b/.test(b.proof)).length,constructor:bs.filter(b=>/^constructor\b/.test(b.proof)).length};}
const parent=P.blocks(S("d7914ca4a4c2987eecb29987a2171e9d49a9be91"));
eq("audit.closed_parent.counts",counts(parent),{assertions:456,arguments:4585,complete_bodies:264,terminal_rfl:258,recursive:5,constructor:1});
function audit(d,b,id){ok(id+".present",!!b);if(!b)return;eq(id+".args",b.args,d.args);eq(id+".binders",norm(b.binders),norm(d.binders));ok(id+".namespace",b.opens.includes(d.namespace));
if(d.qualified==="DecimalDigits.carry"){eq(id+".type",norm(b.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");eq(id+".proof",norm(b.proof),"funext n cases n <;> rfl");}
else if(d.kind==="theorem"){eq(id+".type",norm(b.type),norm(d.type));eq(id+".application",norm(b.proof),norm("exact "+d.qualified+" "+d.args.join(" ")));}
else{const op=d.type==="Prop"?"↔":"=",at=b.type.indexOf(op);ok(id+".operator",at>=0);eq(id+".lhs",norm(b.type.slice(0,at)),norm(d.qualified+" "+d.args.join(" ")));eq(id+".definition",outer(b.type.slice(at+op.length)),outer(d.body));eq(id+".proof",norm(b.proof),d.type==="Prop"?"exact Iff.rfl":"exact rfl");}}
let previous=parent;const stageAudits=[];
for(const[tag,api,publicPin,fullPin,expectedPub,expectedFull]of[
["port",A,"623c43eaf0c46542ca827e31d5bd3119bd0464e3","72692b1b866aaec812dea66532d054763b719ee9",{assertions:2,arguments:40,complete_bodies:0,terminal_rfl:0,recursive:0,constructor:0},{assertions:458,arguments:4625,complete_bodies:264,terminal_rfl:258,recursive:5,constructor:1}],
["consumer",C,"6cba774b689e3f1c056f5c1d4df3b48508c8332d","4c50627ecf4e3c52628a49b4f8269f3075c7df9c",{assertions:2,arguments:27,complete_bodies:1,terminal_rfl:1,recursive:0,constructor:0},{assertions:460,arguments:4652,complete_bodies:265,terminal_rfl:259,recursive:5,constructor:1}]]){
const pub=P.blocks(S(publicPin)),full=P.blocks(S(fullPin)),fm=new Map(full.map(b=>[b.query,b])),ds=api.own_declarations.filter(d=>!d.header.startsWith("private "));
eq(tag+".public.counts",counts(pub),expectedPub);eq(tag+".full.counts",counts(full),expectedFull);eq(tag+".full.unique",fm.size,full.length);
for(const[k,pin,bs]of[["public",publicPin,pub],["full",fullPin,full]])eq(tag+"."+k+".query_order",[...S(pin).matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),bs.map(b=>b.query));
for(let n=0;n<previous.length;n++)eq(tag+".inherited.literal."+n,full[n].block,previous[n].block);
for(let n=0;n<ds.length;n++){audit(ds[n],pub[n],tag+".public."+ds[n].name);eq(tag+".appended.literal."+n,full[previous.length+n].block,pub[n].block);}
for(const d of api.supplied_and_used_contracts)audit(d,fm.get(d.qualified),tag+".imported."+d.qualified);
ok(tag+".carry_owner",!/\bFoldedDecimal\.carry\b/.test(S(fullPin)));
stageAudits.push({tag,public:counts(pub),full:counts(full)});previous=full;
}
const carry=byName.carry;eq("carry.exact_defining_span",S(carry.owner).slice(carry.offset,carry.offset+carry.declaration.length),carry.declaration);
eq("carry.declared_owner",carry.namespace,"DecimalDigits");

let portForward=S(V.source.initial.git_blob);
eq("port.inverse.initial",H.ident(portForward),V.source.initial);
for(let n=0;n<V.source.spans.length;n++){const x=V.source.spans[n];portForward=literalChange("port.inverse.span."+n,portForward,x.before,x.after);}
eq("port.inverse.span_count",V.source.spans.length,3);eq("port.inverse.forward",portForward,S(PORT));
let portReverse=S(PORT);for(let n=V.source.spans.length-1;n>=0;n--){const x=V.source.spans[n];portReverse=literalChange("port.inverse.reverse."+n,portReverse,x.after,x.before);}
eq("port.inverse.reverse",portReverse,S(V.source.initial.git_blob));eq("port.inverse.selected",V.source.selected,H.ident(S(PORT)));
eq("port.inverse.original_core",V.original_private_core,A.original_proof_owner.private_core);
const prefix=V.caller_literal_prefix,core=V.original_private_core.declaration;
const start=core.indexOf(prefix.before_start),end=core.indexOf(prefix.before_end,start);
ok("port.caller_donor.start",start>=0);ok("port.caller_donor.end",end>start);
eq("port.caller_donor.literal",core.slice(start,end),prefix.body);has("port.caller_donor.used",ao.u11_earlier_q_one_same_corridor.body,prefix.body);
eq("consumer.inverse.base",CV.source.base,"NEW_ADDITIVE_MODULE");eq("consumer.inverse.selected",CV.source.selected,H.ident(S(CONSUMER)));
let constructed=CV.source.template;
eq("consumer.copy.count",CV.source.copies.length,3);
for(const copy of CV.source.copies){const source=S(copy.owner.git_blob),d=E.apiDecl(source,copy.name,copy.owner.git_blob);eq("consumer.copy.owner."+copy.name,H.ident(source),copy.owner);eq("consumer.copy.donor."+copy.name,clean(d.declaration),copy.declaration);eq("consumer.copy.identity."+copy.name,H.ident(copy.declaration),copy.identity);eq("consumer.copy.selected."+copy.name,co[copy.name].declaration,copy.declaration);constructed=literalChange("consumer.copy.template."+copy.name,constructed,copy.placeholder,copy.declaration);}
let extractionSteps=0,extractionOccurrences=0;
function indexed(id,text,steps){let result=text;for(let n=0;n<steps.length;n++){const x=steps[n],before=result;eq(id+"."+n+".before_identity",H.ident(before),x.before_identity);eq(id+"."+n+".unit",x.offset_unit,"UTF16_CODE_UNITS");const occurrences=[];let at=0;while((at=before.indexOf(x.before,at))>=0){occurrences.push(at);at+=x.before.length;}
eq(id+"."+n+".occurrences",occurrences,x.spans.map(s=>s.before_offset));
let next=before;for(let t=x.spans.length-1;t>=0;t--){const span=x.spans[t];eq(id+"."+n+"."+t+".old",next.slice(span.before_offset,span.before_offset+x.before.length),x.before);next=next.slice(0,span.before_offset)+x.after+next.slice(span.before_offset+x.before.length);}
for(let t=0;t<x.spans.length;t++){const span=x.spans[t];eq(id+"."+n+"."+t+".shift",span.after_offset,span.before_offset+t*(x.after.length-x.before.length));eq(id+"."+n+"."+t+".new",next.slice(span.after_offset,span.after_offset+x.after.length),x.after);}
eq(id+"."+n+".after_identity",H.ident(next),x.after_identity);
let reverse=next;for(let t=x.spans.length-1;t>=0;t--){const span=x.spans[t];reverse=reverse.slice(0,span.after_offset)+x.before+reverse.slice(span.after_offset+x.after.length);}
eq(id+"."+n+".reverse",reverse,before);result=next;}return result;}
for(const ex of CV.source.extractions){const donor=E.apiDecl(S(ex.owner.git_blob),ex.declaration,ex.owner.git_blob);const from=donor.declaration.indexOf(ex.start),to=ex.end===null?donor.declaration.length:donor.declaration.indexOf(ex.end,from);
ok("consumer.extract."+ex.name+".start",from>=0);ok("consumer.extract."+ex.name+".end",to>from);eq("consumer.extract."+ex.name+".original",donor.declaration.slice(from,to),ex.original);eq("consumer.extract."+ex.name+".original_identity",H.ident(ex.original),ex.original_identity);
const selected=indexed("consumer.extract."+ex.name,ex.original,ex.steps);eq("consumer.extract."+ex.name+".selected",selected,ex.selected);eq("consumer.extract."+ex.name+".selected_identity",H.ident(selected),ex.selected_identity);constructed=literalChange("consumer.extract.template."+ex.name,constructed,ex.placeholder,selected);extractionSteps+=ex.steps.length;extractionOccurrences+=ex.steps.reduce((a,x)=>a+x.spans.length,0);}
eq("consumer.extraction.steps",extractionSteps,25);eq("consumer.extraction.occurrences",extractionOccurrences,209);eq("consumer.template.forward",constructed,S(CONSUMER));
let reverseTemplate=S(CONSUMER);for(const ex of [...CV.source.extractions].reverse())reverseTemplate=literalChange("consumer.template.reverse.extract."+ex.name,reverseTemplate,ex.selected,ex.placeholder);for(const copy of [...CV.source.copies].reverse())reverseTemplate=literalChange("consumer.template.reverse.copy."+copy.name,reverseTemplate,copy.declaration,copy.placeholder);
eq("consumer.template.reverse",reverseTemplate,CV.source.template);
const pre=CV.preseal_normalization;eq("consumer.normalization.initial",S(pre.original_identity.git_blob),pre.original);eq("consumer.normalization.selected",S(CONSUMER),pre.selected);
const normalized=indexed("consumer.normalization",pre.original,pre.steps);eq("consumer.normalization.final",normalized,S(CONSUMER));eq("consumer.normalization.steps",pre.steps.length,2);
for(const d of C.own_declarations){const initial=E.apiDecl(pre.original,d.name,pre.original_identity.git_blob);for(const key of["name","qualified","namespace","kind","header","binders","type","args","arity"])eq("consumer.normalization.api."+d.name+"."+key,initial[key],d[key]);if(d.kind==="def")eq("consumer.normalization.definition."+d.name,clean(initial.body),d.body);}

function authorInputs(pin){const manifest=J(pin),input={};for(const x of manifest.inputs){input[x.key]=S(x.identity.git_blob);eq("author_manifest."+pin+"."+x.key,H.ident(input[x.key]),x.identity);}return{manifest,input};}
const portAI=authorInputs("bb770ca348d0791cd9c7220983f02bb4ca3af010"),consumerAI=authorInputs("34a93c7a9234503da90d490c81c03302f1f58008");
for(const[tag,ai,generator,publicPin,fullPin,inverse]of[
["port",portAI,"bd3990c152cf9705fa325926f0a88973d4ab4425","623c43eaf0c46542ca827e31d5bd3119bd0464e3","72692b1b866aaec812dea66532d054763b719ee9",V],
["consumer",consumerAI,"3fb73e64cc3d79c9e288457561cd89185b3e16f3","6cba774b689e3f1c056f5c1d4df3b48508c8332d","4c50627ecf4e3c52628a49b4f8269f3075c7df9c",CV]]){
const made=Function(S(generator)+";return generate;")()(ai.input);
eq(tag+".generator.public",made.publicBody,S(publicPin));eq(tag+".generator.full",made.fullBody,S(fullPin));
const gr=inverse.generator_reuse;let g=S(gr.owner.git_blob);for(let n=0;n<(gr.changes||gr.spans).length;n++){const x=(gr.changes||gr.spans)[n];g=literalChange(tag+".generator.inverse."+n,g,x.before,x.after);}eq(tag+".generator.reconstruction",g,S(generator));
}
const authorReplays=[];
for(const[tag,ai,checker,report,complete,receipt,expected]of[
["port",portAI,"4db7cd2f3e7cbf819c7cd13d4876ef2f9312f134","99162e3251edf105fe735dd2db627d65f147b1d9","71704c98eb018aa86e66e384ed4fedf4eb8ecd30","cef9e40c7155bb5579e16f0a6dec4dac1aeeb35d",3278],
["consumer",consumerAI,"723a280a68d79ffe53afc6349d1abb476b87ea2f","9d65b504b2f01683d34d9de59ad399180466d27f","2b2697ce2fa8cc6607238959cf61d2c069edd503","78bee8ceca71279cff3ab4efed869f06377c827f",3874]]){
const out=Function(S(checker)+";return check;")()(ai.input,ai.manifest),text=JSON.stringify(out,null,2)+"\n";
eq(tag+".author.report",text,S(report));eq(tag+".author.total",out.total,expected);eq(tag+".author.passed",out.passed,expected);eq(tag+".author.failed",out.failed,0);
const carrier=J(complete),cr=J(receipt);eq(tag+".author.complete_identity",H.ident(S(complete)),cr.complete);eq(tag+".author.members",carrier.members.length,tag==="port"?20:18);eq(tag+".author.member_count",cr.member_count,carrier.members.length);
for(let n=0;n<carrier.members.length;n++){const m=carrier.members[n];eq(tag+".author.member."+n,H.ident(m.body),m.identity);eq(tag+".author.member_receipt."+n,cr.members[n].identity,m.identity);eq(tag+".author.member_read."+n,cr.members[n].whole_readback,true);}
authorReplays.push({stage:tag,total:out.total,passed:out.passed,failed:out.failed,report:H.ident(text)});
}
const pc=J("079f1f652df90297f71a91698e0469648f460044"),pr=J("9ac6eecb36cb8ef44916bd14e352871b80d4fb61");
eq("closed_parent.complete_identity",H.ident(S("079f1f652df90297f71a91698e0469648f460044")),pr.complete);
eq("closed_parent.records",pc.records.length,10);
for(let n=0;n<pc.records.length;n++)eq("closed_parent.record."+n,H.ident(pc.records[n].body),pc.records[n].identity);
const binding=J("eb31ae72370987a97349435343eb5f6c66e72aee");
eq("closed_parent.binding_complete",binding.complete,H.ident(S("079f1f652df90297f71a91698e0469648f460044")));
eq("closed_parent.binding_receipt",binding.receipt,H.ident(S("9ac6eecb36cb8ef44916bd14e352871b80d4fb61")));
eq("closed_parent.binding_unchanged_pending",binding.prior_pending_labels_changed,false);
eq("closed_parent.chronology_decision",binding.chronology_decision,H.ident(S("bc7496a65b9a852b02fc0fdeca4b599b9281cba8")));
eq("closed_parent.exclusion_decision",binding.exclusion_decision,H.ident(S("63fab1b89a956852c5f98b4611db04cae2205ba3")));
const oc=J("84f113b279284ebb1b677002c16c401f0bb3e613");let corrected=S(oc.original_checker.git_blob);
for(let n=0;n<oc.spans.length;n++)corrected=literalChange("author.observer.checker."+n,corrected,oc.spans[n].before,oc.spans[n].after);
eq("author.observer.checker_selected",corrected,S(oc.selected_checker.git_blob));eq("author.observer.no_source_change",oc.candidate_source_changes,0);eq("author.observer.no_audit_change",oc.candidate_audit_changes,0);
const correction=J("a017113ef2e03543007e7391b480d6140ffeb072"),inverseCorrection=J("c893c8a1002fb2b9a04de2aa8ecbaefb684a8e56"),correctionComplete=J("41fb646d28055387f7b8e06cfc2684df1710ba30"),correctionReceipt=J("2f07df2056fd91ebb9ca6c1be4135aa2d4405534");
eq("metadata.finding",correction.finding,H.ident(S("fd171df12c30fe71a99858564fe5b8dc191d0262")));
eq("metadata.inverse",correction.exact_inverse,H.ident(S("c893c8a1002fb2b9a04de2aa8ecbaefb684a8e56")));
eq("metadata.complete",correctionReceipt.complete,H.ident(S("41fb646d28055387f7b8e06cfc2684df1710ba30")));
eq("metadata.members",correctionComplete.members.length,6);
for(let n=0;n<correctionComplete.members.length;n++){const m=correctionComplete.members[n];eq("metadata.member."+n,H.ident(m.body),m.identity);}
eq("metadata.spans",inverseCorrection.spans.length,2);
for(let n=0;n<inverseCorrection.spans.length;n++){const x=inverseCorrection.spans[n];eq("metadata."+n+".before_identity",H.ident(x.original),x.before_identity);eq("metadata."+n+".after_identity",H.ident(x.selected),x.after_identity);eq("metadata."+n+".before","Q4=9",x.before);eq("metadata."+n+".after","Q4=8",x.after);eq("metadata."+n+".offset",x.original.indexOf(x.before),x.offset);eq("metadata."+n+".original_remote",S(x.before_identity.git_blob),x.original);eq("metadata."+n+".selected_remote",S(x.after_identity.git_blob),x.selected);eq("metadata."+n+".forward",literalChange("metadata."+n+".change",x.original,x.before,x.after),x.selected);}
for(const[k,identity]of Object.entries(correction.unchanged))eq("metadata.unchanged."+k,H.ident(S(identity.git_blob)),identity);
eq("metadata.source_changes",correction.source_changes,0);eq("metadata.audit_changes",correction.audit_changes,0);eq("metadata.api_changes",correction.api_changes,0);eq("metadata.compiler_events",correction.compiler_events,[]);
has("metadata.true_q4",byName.EightEntryPorts.body,"q 4 = 8");
eq("metadata.supply_selected",J("c991a00cea00166837075738d94ce5f859aaec6c").u11_caller.i_lower_bound,J("e005d7dbfb7b97d11aebd64a640e64110ceb09b7").u11_caller.i_lower_bound.replace("Q4=9","Q4=8"));

const generic=ao.earlier_q_one_from_before_ports,adapter=ao.u11_earlier_q_one_same_corridor,ports=co.EarlierQOneActualPorts,consumer=co.actual_earlier_q12_impossible,endpoint=co.earlier_q_one_not_after_twelve;
eq("generic.arity",generic.arity,13);eq("generic.args",generic.args,["W","P","q","h","p","g","k","n","before","inside","qOne","qEight","flat"]);
eq("generic.result",generic.type,"HighNineU11EarlierQOneAt W P q h p g (4 + n)");
eq("generic.before_calls",[...generic.body.matchAll(/\bbefore\s+(?:n|\()/g)].length,3);
ordered("generic.actual_before_order",generic.body,["have atN := before n (by omega)","have atW := before (n + 1) (by omega)","have atZ := before (n + 2) inside","have hpZ := atZ.1.2.1","have hpW := atW.1.2.1"]);
for(const part of[
"3 + (n + 1) = 4 + n","3 + (n + 2) = 5 + n","have gN : g (3 + n) = 9 := atN.1.1.1","have gW : g (4 + n) = 9 := atW.1.1.1",
"have qZ := atZ.2.1","rw [GrowingAdjacentTransition, qEight] at qZ","have qZReflected : carry q (W - (5 + n)) = 0 := by omega",
"have qW := atW.2.1","rw [GrowingAdjacentTransition, wPrevious, wNext, wQReflected, qOne, qZReflected] at qW",
"rw [qWPorts.1, qWPorts.2] at qWEquation","rw [qWPorts.2] at qWOuter",
"have requiredH : h (3 + n) = 12 := by","have qN := atN.2.1","rw [GrowingAdjacentTransition, qNZero] at qN","have upperH : h (3 + n) ≤ 10 := by omega",
"have priorQ : q (3 + n) = 3 ∨ q (3 + n) = 12 := by","have priorQ : q (3 + n) = 8 ∨ q (3 + n) = 17 := by",
"refine ⟨atW, qOne, ?_, ?_, ?_, ?_, ?_⟩"])has("generic.actual."+part,generic.body,part);
ordered("generic.alias_exclusion",generic.body,["rcases hpModes with one | four | nine","have qNZero","have requiredH","have qN :=","have upperH"]);
eq("adapter.arity",adapter.arity,27);eq("adapter.original_binders",adapter.binders,A.original_proof_owner.private_core.binders);eq("adapter.original_args",adapter.args,A.original_proof_owner.private_core.args);
eq("adapter.entire_entrance_first",fields(adapter.type)[0],"HighNineU11ZeroEntranceAt L W P a r u v q h p g s");
eq("adapter.old_conclusion_retained",fields(adapter.type).slice(1),fields(A.original_proof_owner.private_core.type));
ordered("adapter.room_before_call",adapter.body,["refine ⟨profile, ?_⟩","have iFour : 4 ≤ i := by omega","have iSeven : 7 ≤ i := by","have corridor : i - 6 + 2 < k := by omega","have supplied := earlier_q_one_from_before_ports"]);
for(const part of["have qOne : q (s - 4) = 1 := wUV.1","have qEight : q (s - 3) = 8 := zUV.1","have system := old.1.1.1","rw [atFour] at qTenI","rw [atFive] at uOrdinaryI","rw [atSix] at qTenI","have oneIndex : 4 + (i - 6) = s - 4 := by omega","have eightIndex : 5 + (i - 6) = s - 3 := by omega","exact ⟨iSeven, by simpa only [oneIndex] using supplied⟩"])has("adapter.actual."+part,adapter.body,part);
eq("adapter.generic_once",[...adapter.body.matchAll(/\bearlier_q_one_from_before_ports\b/g)].length,1);
eq("actual_ports.arity",ports.arity,7);
eq("actual_ports.whole_definition",fields(ports.body),[
"5 ≤ w","w < L","u w = 9","v w = 0","carry u w = 1","carry v w = 0","carry u (W - w) = 1","carry v (W - w) = 0","r w = 9","carry r w = 0","carry r (W - w) = 1","a (w - 1) = 1 + 9 * carry a w","carry a (L - (w - 1)) = carry a w"]);
eq("consumer.private.arity",consumer.arity,19);
eq("consumer.public.arity",endpoint.arity,20);
eq("consumer.public.args",endpoint.args,["L","W","P","a","r","u","v","q","h","p","g","k","n","system","before","inside","qOne","qEight","flat","actual"]);
eq("consumer.public.full_result",fields(endpoint.type),[
"EarlierQOneActualPorts L W a r u v (4 + n)","HighNineU11EarlierQOneAt W P q h p g (4 + n)","q (3 + n) ≠ 12"]);
eq("consumer.public.port_call_once",[...endpoint.body.matchAll(/\bearlier_q_one_from_before_ports\b/g)].length,1);
eq("consumer.public.core_call_once",[...endpoint.body.matchAll(/\bactual_earlier_q12_impossible\b/g)].length,1);
ordered("consumer.public.retention",endpoint.body,["have supplied := earlier_q_one_from_before_ports","refine ⟨actual, supplied, ?_⟩","intro twelve","have previous : 4 + n - 1 = 3 + n := by omega","exact actual_earlier_q12_impossible"]);
has("consumer.public.same_ordered_arguments",endpoint.body,"exact actual_earlier_q12_impossible L W P a r u v q h p g k (4 + n) system before (by omega) actual supplied (by simpa only [previous] using twelve)");
ok("consumer.no_special_terminal_premise",!/\b(?:HighDirectFlat|HighNineU11Sigma|HighNineU11ZeroEntrance|count|sameExit|FirstGReturn|PostReturn)\b/.test(endpoint.binders));
ordered("consumer.room_before_maps",consumer.body,["rcases actual with","rcases system with","have nNext :","have atN := before (w - 4)","have atD := before (w - 5)","have uN := actual_ng_cell"]);
for(const part of[
"have beforeN : 3 + (w - 4) = w - 1 := by omega","have beforeD : 3 + (w - 5) = w - 2 := by omega",
"have uN := actual_ng_cell W u (w - 1) au endU (by omega)","have vN := actual_ng_cell W v (w - 1) av endV (by omega)",
"have rN := actual_ng_cell W r (w - 1) ar endR (by omega)",
"have aNEmitted := actual_growing_eq L a (w - 1) aa endA (by omega) (by omega)",
"have rDBound : r (w - 2) + carry a (w - 1) ≤ 13 + carry a (w - 2) ∧ r (w - 2) ≤ 14 := by",
"have qDModes : q (w - 2) = 1 ∨ q (w - 2) = 9 ∨ q (w - 2) = 10 := by",
"have qDOne : q (w - 2) = 1 := by",
"have uvD : u (w - 2) = 9 ∧ v (w - 2) = 0 ∧ carry u (w - 2) = 1 ∧ carry v (w - 2) = 1 ∧ carry u (W - (w - 2)) = 1 ∧ carry v (W - (w - 2)) = 0 := by",
"have rDProfiles :","have hpNFour :","have qDPorts :","have hDBound : h (w - 2) ≤ 11 := by",
"have hpDNine : h (w - 2) = 9 ∧ p (w - 2) = 9 ∧ carry h (w - 2) = 1 ∧ carry h (P - (w - 2)) = 0 ∧ carry p (w - 2) = 0 ∧ carry p (P - (w - 2)) = 1 := by",
"have qEModes : q (w - 3) = 8 ∨ q (w - 3) = 17 := by",
"have uELarge : 16 ≤ u (w - 3) := by","have rELarge : 17 ≤ r (w - 3) := by",
"have aZQuot := folded_carry_transition a L (w - 4) (by omega) aa.2.2.2.1",
"have aEEmitted := actual_growing_eq L a (w - 3) aa endA ePositive (by omega)",
"have rEUpper : r (w - 3) ≤ 15 := by","have rEUpper : r (w - 3) ≤ 9 := by"
])has("consumer.actual."+part,consumer.body,part);
ordered("consumer.correlated_one_one",consumer.body,["have rDBound","have qDModes","have qDOne","have uvD :","have rDProfiles :","have hpNFour :","have hpDNine :","have qEModes :","have uELarge","have rELarge","rcases rDProfiles with nine | fourteen"]);
has("consumer.shifted_outer",co.actual_growing_eq.type,"10 * (carry a (i + 1) + carry a (L - (i - 1)))");
has("consumer.true_reflection",co.actual_ng_cell.type,"Cell (a i) (nextColumns a L i) (carry a i) (carry a (L - i)) (carry a (i + 1)) (carry a (L - (i + 1)))");
const s1=J("c991a00cea00166837075738d94ce5f859aaec6c"),s2=J("e4e7fee460eec790d101780b95a4f7c132f1009d");
eq("supply.port.generic_arguments",s1.generic.inputs,generic.args);eq("supply.port.adapter_arguments",s1.u11_caller.inputs,adapter.args);
eq("supply.consumer.arguments",s2.public_inputs,endpoint.args);eq("supply.consumer.system_owner",s2.same_system.owner,"32e190756b755826b57422246af4c528bd66edca");
eq("supply.consumer.actual_retained",s2.actual_record.retained_first,true);eq("supply.port.new_caller_premises",s1.u11_caller.new_caller_premises,0);
eq("supply.consumer.profile_not_reproved",s2.kappa_supply.profile_derivation_duplicated,false);
eq("supply.consumer.owner",s2.kappa_supply.owner,"Root");
eq("supply.consumer.remaining",s2.remaining,["q(3+n)=3 in the H4/P9 arm","q(3+n)=8 or17 in the H9/P9 arm","all wider original U11/kappa modes outside the supplied actual-port contract"]);
const q1=byName.HighNineU11EarlierQOneAt;
for(const x of["q (w - 1) = 3 ∨ q (w - 1) = 12","q (w - 1) = 8 ∨ q (w - 1) = 17","FlatNineAt P h p g w"])has("scope.retained_alternative."+x,q1.body,x);
const total=checks.length,passed=checks.filter(x=>x.pass).length;
return{schema:"p196.independent_source_api_checks.v1",status:"SOURCE_DATA_ONLY_UNCOMPILED",selected:[H.ident(S(PORT)),H.ident(S(CONSUMER))],input_count:M.inputs.length,contract_entries:entries.length,distinct_contracts:contracts.length,defining_owners:new Set(contracts.map(x=>x.owner)).size,audits:stageAudits,extraction:{steps:extractionSteps,occurrences:extractionOccurrences},author_replays:authorReplays,total,passed,failed:total-passed,checks,native:0,host:0,provider:0,ref:0,enumeration:0};
}
