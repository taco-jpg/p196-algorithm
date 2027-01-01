const {H,P}=Function(helperSource)();
const cfg=JSON.parse(inputText), rows=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(name,pass,detail){rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
const raw=role=>files[cfg.roles[role].git_blob],json=role=>JSON.parse(raw(role));
check("fixed_helper_identity",eq(H.ident(helperSource),cfg.helper));
for(const[role,id]of Object.entries(cfg.roles))check("whole_body_identity:"+role,eq(H.ident(files[id.git_blob]),id));
const source=raw("SOURCE"),parent=raw("PARENT"),api=json("API"),pa=json("PARENT_API"),gen=json("GENERATOR"),iv=json("INVERSE"),arg=json("ARGUMENT"),ns=json("NAMESPACE_INVERSE");
check("source_api_identity",eq(api.source,cfg.roles.SOURCE));
check("source_generator_identity",eq(gen.source,cfg.roles.SOURCE));
check("api_public_full_identity",eq(api.public,cfg.roles.PUBLIC)&&eq(api.full,cfg.roles.FULL));
check("own_count",api.declarations.length===cfg.expected.own);
for(const d of api.declarations)check("exact_own_declaration:"+d.name,eq(P.apiDecl(source,d.name,cfg.roles.SOURCE.git_blob,d.kind),d));
check("full_parent_contracts_literal",eq(api.used_contracts,[...pa.declarations,...pa.used_contracts]));
check("inherited_and_total_counts",api.used_contracts.length===59&&api.declarations.length+api.used_contracts.length===67);
check("owner_count",new Set([...api.declarations,...api.used_contracts].map(x=>x.owner)).size===21);
for(const c of api.copied_private){const own=api.declarations.find(d=>d.name===c.name),pd=pa.declarations.find(d=>d.name===c.name);check("copied_private:"+c.name,own.declaration===pd.declaration&&own.declaration===c.declaration&&own.offset===c.selected_offset&&pd.offset===c.parent_offset&&c.owner.git_blob===cfg.roles.PARENT.git_blob);}
const reconstructed=iv.source_parts.map(p=>p.kind==="literal"?p.text:P.apiDecl(parent,p.name,cfg.roles.PARENT.git_blob,p.name==="Cell"?"def":"theorem").declaration).join("");
check("selected_source_inverse_whole",reconstructed===source);
for(const p of iv.source_parts.filter(p=>p.kind==="parent_declaration"))check("selected_inverse_parent_offset:"+p.name,p.owner===cfg.roles.PARENT.git_blob&&parent.indexOf(P.apiDecl(parent,p.name,p.owner,p.name==="Cell"?"def":"theorem").declaration)===p.offset);
const pub=gen.public_prefix+gen.public_examples.map(x=>x.text).join("\n\n")+gen.public_suffix;
check("public_generator_exact",pub===raw("PUBLIC"));
check("full_generator_exact",gen.full_prefix+raw("PARENT_FULL")+gen.full_suffix===raw("FULL"));
const ds=api.declarations.filter(d=>!d.header.startsWith("private "));
const pblocks=P.assertionBlocks(raw("PUBLIC"));
check("public_examples_from_full_declarations",eq(pblocks,ds.map(P.publicExample)));
function counts(text){const blocks=P.assertionBlocks(text);let args=0;for(const b of blocks){const h=b.split(":= by")[0].replace(/^example\b\s*/,"");args+=P.binderArgs(h.slice(0,P.topColon(h))).length;}return{examples:blocks.length,args,rfl:blocks.filter(b=>/\b(?:Iff\.)?rfl\s*$/.test(b)).length,axioms:(P.scanLean(text).match(/^#print axioms /gm)||[]).length};}
const pc=counts(raw("PUBLIC")),fc=counts(raw("FULL"));
check("public_census",eq(pc,{examples:5,args:83,rfl:1,axioms:5}),pc);
check("full_census",eq(fc,{examples:489,args:5128,rfl:272,axioms:489}),fc);
check("full_definition_classification_retained",api.counts.full[2]===273&&api.counts.terminal_rfl===267&&api.counts.recursive===5&&api.counts.constructor===1);
const newEnd=api.declarations.at(-1),oldEnd=pa.declarations.at(-1);
check("original20_binders_literal",newEnd.binders===oldEnd.binders&&newEnd.arity===20);
check("whole_parent_conclusion_first",newEnd.type.startsWith("("+oldEnd.type+") ∧"));
check("inverse_original20_types",iv.original20.old_type===oldEnd.type&&iv.original20.new_type===newEnd.type);
check("whole_parent_applied_first",newEnd.body.startsWith("by\n  have retained := earlier_q_one_backward_seventeen_one_twelve_bands"));
check("intrinsic_s_band_supply",newEnd.body.includes("have sInside : n - 4 < k")&&newEnd.body.includes("have atS := before (n - 4) sInside")&&newEnd.body.includes("system lower actual.2.1 known atS"));
check("all15_argument_anchors",arg.topics.length===15&&arg.topics.every(t=>source.slice(t.source_offset_utf16,t.source_offset_utf16+t.needle.length)===t.needle));
for(const t of arg.topics)check("argument_decl:"+t.topic,api.declarations.some(d=>d.name===t.declaration));
let literal=0;for(const c of ns.changes){const before=files[c.before.git_blob],after=files[c.after.git_blob],n=c.offset_utf16;check("namespace_exact_forward:"+c.before.git_blob,after===before.slice(0,n)+c.inserted+before.slice(n));check("namespace_exact_inverse:"+c.after.git_blob,before===after.slice(0,n)+after.slice(n+c.inserted.length));check("namespace_52_bytes:"+c.after.git_blob,H.ident(after).bytes-H.ident(before).bytes===52);for(const d of c.declarations){const a=P.apiDecl(before,d.name,c.before.git_blob,d.kind),b=P.apiDecl(after,d.name,c.after.git_blob,d.kind);check("namespace_literal_decl:"+c.after.git_blob+"/"+d.name,a.declaration===b.declaration&&eq(H.ident(a.declaration),d.declaration_identity)&&a.offset===d.old_offset&&b.offset===d.new_offset);literal++;}}
check("all23_mathematical_declarations_literal",literal===23);
check("current_source_owner_open",source.includes("open Direct196Nongrowth.TwoEntryCoupledNineBandCore\n")&&parent.includes("open Direct196Nongrowth.TwoEntryCoupledNineBandCore\n"));
check("full_audit_owner_open",!/\bCoupledPortTransition\b/.test(raw("FULL"))||raw("FULL").includes("open Direct196Nongrowth.TwoEntryCoupledNineBandCore"));
check("public_audit_no_unopened_coupled_use",!/\bCoupledPortTransition\b/.test(raw("PUBLIC")));
const prints=[...P.scanLean(source).matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);check("five_explicit_source_axiom_commands",eq(prints,ds.map(d=>d.qualified)));
check("no_proof_admissions",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(P.scanLean(source)));
check("explicit_source_settings",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
check("prior_namespace_peer_bound",json("CORRECTION_REVIEW").correction_review.passed===2201&&json("CORRECTION_REVIEW").selected.source===cfg.roles.SOURCE.git_blob);
return{schema:"p196-q12-one-eight-author-focused-report-v1",status:rows.every(r=>r.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",checks:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,failures:rows.filter(r=>!r.pass),rows,selection:{source:cfg.roles.SOURCE,public:cfg.roles.PUBLIC,full:cfg.roles.FULL,API:cfg.roles.API,inverse:cfg.roles.INVERSE,argument:cfg.roles.ARGUMENT},mathematical_topics:15,execution:{lean:0,native:0,host:0,provider:0,ref:0}};