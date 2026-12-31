"use strict";
return function review(B, H, S, P, F, reproduction) {
 const checks=[], used=new Set();
 const ok=(id,value,detail)=>checks.push({id,pass:!!value,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>s.replace(/\s+/g," ").trim();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const get=p=>{used.add(p);if(typeof B[p]!=="string")throw Error("Missing exact input "+p);return B[p];};
 const obj=p=>JSON.parse(get(p));
 const identity=(body,id)=>{const x=H.ident(body);return x.bytes===id.bytes&&x.sha256===id.sha256&&x.git_blob===id.git_blob;};
 const unique=(s,t)=>t!==""&&s.split(t).length===2;
 const specs=[
  {tag:"six",complete:"0499085785cb3a5a5b2100e1ded984ba0932ffe0",receipt:"0b5f568802b5c9d3b0d96602fa87dd2281a8330d",sources:["248b9310cb98a84360a676df4970ac37346194d1","45e3e3ccc73dee80ac308cf1ea9845851aae3126"],api:"5ab385872ff1378cc9b8243d09b8f30cee2f8cfd",public:"1b6236a8fc6ffb95c243c2ff66b17ab7ff9bc45f",full:"d8695528bb2630bce7c78e1be83f839ee2b1dc10",inverse:"be0d592c7fee7ca683062e0411f93c3d3c1f0272",counts:[6,89,2],fullCounts:[277,2167,152],members:19,own:37},
  {tag:"seven",complete:"6f3218647b2f834c0ccd4a8cfadf07d4c3fffba1",receipt:"f9a8f9042ed59e838bdb888194c5cb09808cf743",sources:["a3656f45d7ce8dad93e706fa0f521d31a2ee486c"],api:"ec173dd7bd380bb11345150153fb714942a1fc7d",public:"144d8bcdcb1bc4236959c226f9048172aaedb527",full:"b2488445c72d0d54167db6655423ef5e5fa0c26f",inverse:"6cdee0dd4d92d8d1ec0b6e43fbccbbec706d4f7a",counts:[2,23,1],fullCounts:[279,2190,153],members:10,own:10},
  {tag:"eight",complete:"516ee13b611754c53751b579dea184e524ae9b8c",receipt:"4fa6311c709154ddbc96cd8b8f900d6da064460a",sources:["f057fc3938faad8d1ce0371e23dd5027431f888c"],api:"cc2892b076cc3166e6ef69c63f429526d46f1ba3",public:"6e62afd99be10ef5b1166e0f4e277c6e4fa98f5b",full:"ab104abf1376e7453698fd205bfea0c2572fdce3",inverse:"3c120603299b778c4d8b4105ea48265e178dcb39",counts:[2,24,1],fullCounts:[281,2214,154],members:10,own:10}
 ];
 const stages={};
 function parseAudit(pin){return P.blocks(get(pin)).map(b=>({...b,opens:[...new Set(b.opens)]}));}
 function counts(bs){return[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/\brfl\b/.test(b.proof)||b.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length];}
 function declarationChecks(tag,d,a){
   for(const k of ["name","qualified","namespace","private","kind","header","binders","type"])
    ok(tag+"."+d.name+"."+k,d[k]===a[k]);
   ok(tag+"."+d.name+".arguments",same(d.args,a.args));
   if(a.body===null) ok(tag+"."+d.name+".proof_body_not_an_API_field",d.kind==="theorem");
   else ok(tag+"."+d.name+".body",clean(d.body)===clean(a.body));
 }
 function auditChecks(tag,bs,ds){
  ok(tag+".inventory",same(bs.map(x=>x.query),ds.map(x=>x.qualified)));
  for(let i=0;i<ds.length;i++){
   const d=ds[i],a=bs[i]; if(!a){ok(tag+"."+d.name+".present",false);continue;}
   ok(tag+"."+d.name+".binders",norm(a.binders)===norm(d.binders));
   ok(tag+"."+d.name+".ordered_arguments",same(a.args,d.args));
   const expected=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+clean(d.body)+")":d.type;
   ok(tag+"."+d.name+".full_type",norm(a.type)===norm(expected));
   ok(tag+"."+d.name+".proof",norm(a.proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
   ok(tag+"."+d.name+".owner_namespace_before",a.opens.includes(d.namespace));
  }
 }
 for(const s of specs){
  const c=obj(s.complete),r=obj(s.receipt),api=obj(s.api);
  ok(s.tag+".carrier.pin",H.ident(get(s.complete)).git_blob===s.complete);
  ok(s.tag+".receipt.pin",H.ident(get(s.receipt)).git_blob===s.receipt);
  ok(s.tag+".receipt.binds.complete",identity(get(s.complete),r.complete));
  ok(s.tag+".member.count",c.members.length===s.members);
  const names=c.members.map(m=>m.path||m.name);
  ok(s.tag+".member.names.unique",new Set(names).size===names.length);
  for(const m of c.members){const name=m.path||m.name;ok(s.tag+".member."+name,identity(m.body,m.identity));ok(s.tag+".remote.member."+name,get(m.identity.git_blob)===m.body);}
  const ds=s.sources.flatMap(pin=>S.scan(get(pin)).map(d=>({...d,source:pin})));
  ok(s.tag+".declaration.count",ds.length===s.own);
  ok(s.tag+".api.count",api.own.length===ds.length);
  for(const d of ds){const a=api.own.find(x=>x.qualified===d.qualified);ok(s.tag+"."+d.name+".api.exists",!!a);if(a)declarationChecks(s.tag,d,a);}
  for(const pin of s.sources){
   const masked=P.mask(get(pin));
   ok(s.tag+"."+pin+".autoImplicit",masked.includes("set_option autoImplicit false"));
   ok(s.tag+"."+pin+".no_new_axiom_or_placeholder",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(masked));
  }
  const pub=parseAudit(s.public),full=parseAudit(s.full);
  ok(s.tag+".public.counts",same(counts(pub),s.counts));
  ok(s.tag+".full.counts",same(counts(full),s.fullCounts));
  ok(s.tag+".full.unique_queries",new Set(full.map(x=>x.query)).size===full.length);
  ok(s.tag+".declared_carry_owner",!/\bFoldedDecimal\.carry\b/.test(P.mask(get(s.full))));
  auditChecks(s.tag+".public",pub,ds.filter(d=>!d.private));
  for(const a of pub){const found=full.find(b=>b.query===a.query);ok(s.tag+".full.preserves."+a.query,!!found&&same([a.binders,a.args,a.type,a.proof],[found.binders,found.args,found.type,found.proof]));}
  const iv=obj(s.inverse);
  for(const f of iv.new_files){ok(s.tag+".newfile."+f.path+".absent_preimage",f.before===null);ok(s.tag+".newfile."+f.path+".exact_body",identity(f.body,f.after)&&get(f.after.git_blob)===f.body);}
  const v=iv.full_audit,pre=v.prefix||v.forward.prepend,post=v.suffix||v.forward.append,base=v.base||v.before;
  ok(s.tag+".audit.forward",pre+get(base.git_blob)+post===get(v.after.git_blob));
  ok(s.tag+".audit.inverse",get(v.after.git_blob).slice(pre.length,get(v.after.git_blob).length-post.length)===get(base.git_blob));
  const inherited=parseAudit(base.git_blob);
  ok(s.tag+".whole_parent_audit",get(s.full).includes(get(base.git_blob)));
  for(let i=0;i<inherited.length;i++){const a=inherited[i],b=full[i];ok(s.tag+".inherited."+i+"."+a.query,!!b&&same([a.query,a.binders,a.args,a.type,a.proof],[b.query,b.binders,b.args,b.type,b.proof]));}
  stages[s.tag]={s,c,r,api,ds,pub,full,iv};
 }
 const six=stages.six,seven=stages.seven,eight=stages.eight;
 
 const rawPublic=six.ds.filter(d=>!d.private&&d.source===six.s.sources[0]);
 const actualPublic=six.ds.filter(d=>!d.private&&d.source===six.s.sources[1]);
 auditChecks("six.raw_component",parseAudit("cb0406928f65f21c951af3fe3af1c884a817f6a1"),rawPublic);
 auditChecks("six.actual_component",parseAudit("9f5270ee0c3f165a3bbd770e84f06e2742bc873f"),actualPublic);
 const actualAudit=parseAudit("9f5270ee0c3f165a3bbd770e84f06e2742bc873f")[0];
 for(const ns of ["SevenColumnProjection","Actual196FourteenSourceEighteenZeroReturn","Actual196TwoFourteenOuterAncestry","Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor","Direct196Nongrowth.TwoEntryTenSeventeenIncomingSix"])
  ok("actual.audit.explicit_dependency_namespace."+ns,actualAudit.opens.includes(ns));
 const importContracts=[
  [six.s.sources[0],["P196.Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts","P196.Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor"]],
  [six.s.sources[1],["P196.Direct196Nongrowth.TwoEntryTenSeventeenIncomingSix","P196.Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor"]],
  [seven.s.sources[0],["P196.Direct196Nongrowth.TwoEntryTenSeventeenIncomingSix"]],
  [eight.s.sources[0],["P196.Direct196Nongrowth.TwoEntryTenSeventeenIncomingSeven"]]
 ];
 for(const[pin,expected]of importContracts)ok("imports."+pin,same([...get(pin).matchAll(/^import (.+)$/gm)].map(m=>m[1]),expected));
 ok("supplier.literal_module_import",get("653cca964c934cd700f5e460ba1659b60a44d50a").includes("import P196.Actual196TwoFourteenOuterFirstRows"));
 ok("supplier.API.selected_identity",six.api.actual_supply.selected_supplier.git_blob==="548575a4c343217174f34d8cf4f109daeffe7618");

const usedDs=six.api.used.map(a=>{const ds=S.scan(get(a.source.git_blob));const d=ds.find(d=>d.name===a.name);ok("supplier."+a.name+".present",!!d);if(d)declarationChecks("supplier",d,a);return d;});
 auditChecks("supplier.used",parseAudit("960afcbe0e0e947d6a38d2b8a0ad6fcfbb463a31"),usedDs);
 ok("supplier.used.counts",same(counts(parseAudit("960afcbe0e0e947d6a38d2b8a0ad6fcfbb463a31")),[8,34,7]));
 for(const a of six.api.copied_private){
  const d=six.ds.find(d=>d.name===a.name),donor=S.scan(get(a.owner.git_blob)).find(d=>d.name===a.name);
  ok("six.copied."+a.name,!!d&&!!donor&&clean(d.declaration)===clean(donor.declaration));
  ok("six.copied.identity."+a.name,!!d&&identity(clean(d.declaration),a.declaration_identity));
 }
 const helperNames=["Cell","actual_ng_cell","actual_growing_eq","GCell","actual_growing_cell","mapped_flat_cell","mapped_growing_cell"];
 for(const [label,parent,child]of[["seven",six,seven],["eight",seven,eight]])for(const name of helperNames){
   const a=parent.ds.find(d=>d.name===name),b=child.ds.find(d=>d.name===name);
   ok(label+".helper."+name,clean(a.declaration)===clean(b.declaration));
 }
 const supply=six.ds.find(d=>d.name==="supply_same_outer_history");
 const supplyDonor=S.scan(get("653cca964c934cd700f5e460ba1659b60a44d50a")).find(d=>d.name===supply.name);
 ok("actual.supply.helper.literal",clean(supply.declaration)===clean(supplyDonor.declaration));
 ok("actual.supply.helper.identity",identity(clean(supply.declaration),six.api.actual_supply.whole_original_helper_identity));
 ok("actual.supply.548575.once",(P.mask(get(six.s.sources[1])).match(/\bactual_two_fourteen_incoming_history\b/g)||[]).length===1);
 ok("actual.supply.call.same_C",norm(supply.body).includes("actual_two_fourteen_incoming_history (t - 11) H c"));
 for(const needle of ["t - 11","t - 12","t - 13","columnSum c H","columnSum e I","columnSum f J"])ok("actual.supply."+needle,supply.declaration.includes(needle)||get(six.s.sources[1]).includes(needle));
 const compact=six.ds.find(d=>d.name==="same_actual_seventeen_outer_six");
 ok("actual.original9.not_reauthored",!/\bcomplete_four_first_hit|\bOriginalNine/.test(compact.header));
 ok("actual.supply.called.once",(compact.body.match(/\bsupply_same_outer_history\b/g)||[]).length===1);
 ok("actual.raw.called.once",(compact.body.match(/\bsame_seventeen_outer_six\b/g)||[]).length===1);
 ok("actual.beforeB.beforeC.retained",compact.type.includes("SameNongrowingFourStep (t - 9) L a b K")&&compact.type.includes("SameNongrowingFourStep ((t - 9) - 1) K b c H")&&compact.body.includes("restricted.1, beforeB, beforeC"));
 ok("actual.supplied_history.retained",compact.body.includes("supplied, restricted.2.1, restricted.2.2.2"));
 const d6=six.ds.find(d=>d.name==="same_seventeen_outer_six"),d7=seven.ds.find(d=>d.name==="same_seventeen_outer_seven"),d8=eight.ds.find(d=>d.name==="same_seventeen_outer_eight");
 const old7=d7.binders.slice(d7.binders.indexOf("(old : ")+7,-1),old8=d8.binders.slice(d8.binders.indexOf("(old : ")+7,-1);
 ok("chain.seven.exact_old_input",norm(old7)===norm(d6.type));
 ok("chain.eight.exact_old_input",norm(old8)===norm(d7.type));
 ok("chain.seven.whole_old_first",norm(d7.type).startsWith("("+norm(d6.type)+") ∧"));
 ok("chain.eight.whole_old_first",norm(d8.type).startsWith("("+norm(d7.type)+") ∧"));
 ok("chain.seven.same_widths_rows",same(d7.args.slice(0,16),["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f"]));
 ok("chain.eight.same_widths_rows",same(d8.args,d7.args));
 ok("chain.no_new_caller_room",d7.args.length===17&&d8.args.length===17&&!d8.binders.includes("roomJ"));
 const room=d8.body.indexOf("have roomJ : 8 < J"),cell8=d8.body.indexOf("have cellB := mapped_flat_cell L b a 8");
 ok("room.established_before_cell8",room>=0&&cell8>room);
 const roomProof=d8.body.slice(room,cell8);
 for(const needle of ["8 ≤ J","J = 8","carry f 8 = 1","using endF"])ok("room.proof."+needle,roomProof.includes(needle));
 ok("room.zero_cut_prior",d8.body.indexOf("fl8, _fb8, cases7")<room);
 ok("room.true_f_cell",d8.body.includes("mapped_growing_cell J L f e 8 width af endF mapF")&&d8.body.includes("(by omega) roomJ"));
 const ed=eight.ds.find(d=>d.name==="SeventeenOuterEightData");
 const eFields=F(ed.body).map(x=>x.field);
 ok("eight.complete_data_fields",same(eFields,eight.api.new_data_fields.map(x=>x.text)));
 const second=ed.body.slice(ed.body.indexOf("(b 7 = 9"));
 ok("eight.second_family.actual_reflected8",second.includes("9 * carry f (J - 8)"));
 ok("eight.second_family.reflected8_not_fixed",!/\bcarry f \(J - 8\) = [01]\b/.test(second));
 for(const needle of ["carry f 9 = carry f (J - 8)","carry f (J - 8) = (f 8 + carry f (J - 9)) / 10","carry e (L - 9) + carry c (L - 9) + carry b (L - 9) ≤ 2"])ok("eight.port."+needle,ed.body.includes(needle));
 for(const s of [six,seven,eight]){
  const growing=s.ds.find(d=>d.name==="actual_growing_eq");
  ok(s.s.tag+".growing.true_outer_offset",growing.type.includes("carry a (L - (i - 1))")&&growing.body.includes("L - i + 1 = L - (i - 1)"));
  const mapped=s.ds.find(d=>d.name==="mapped_growing_cell");
  ok(s.s.tag+".growing.true_source_width",mapped.header.includes("(room : i < J)")&&mapped.body.includes("actual_growing_cell J s i"));
 }
 const cp=six.iv.checkpoint;
 let forward=get(cp.before.git_blob),reverse=get(cp.after.git_blob);
 for(const [i,op]of cp.operations.entries()){ok("six.inverse.forward.unique."+i,unique(forward,op.before));forward=forward.replace(op.before,op.after);}
 for(const [i,op]of [...cp.operations].reverse().entries()){ok("six.inverse.reverse.unique."+i,unique(reverse,op.after));reverse=reverse.replace(op.after,op.before);}
 ok("six.inverse.forward.whole",forward===get(cp.after.git_blob));ok("six.inverse.reverse.whole",reverse===get(cp.before.git_blob));
 const sc=six.iv.scope_correction;
 ok("six.scope.historical_body",sc.before_body===get(sc.before.git_blob)&&identity(sc.before_body,sc.before));
 ok("six.scope.compact_body",sc.after_body===get(sc.after.git_blob)&&identity(sc.after_body,sc.after));
 const pd=eight.iv.prior_draft;
 forward=get(pd.source.git_blob);reverse=get(pd.selected.git_blob);
 for(const[i,op]of pd.spans.entries()){ok("eight.cleanup.forward.unique."+i,unique(forward,op.before));forward=forward.replace(op.before,op.after);}
 for(const[i,op]of [...pd.spans].reverse().entries()){ok("eight.cleanup.reverse.unique."+i,unique(reverse,op.after));reverse=reverse.replace(op.after,op.before);}
 ok("eight.cleanup.forward.whole",forward===get(pd.selected.git_blob));ok("eight.cleanup.reverse.whole",reverse===get(pd.source.git_blob));
 const draftDs=S.scan(get(pd.source.git_blob));
 for(const d of eight.ds){const before=draftDs.find(x=>x.name===d.name);ok("eight.cleanup.header."+d.name,!!before&&before.header===d.header);if(d.kind==="def")ok("eight.cleanup.definition."+d.name,!!before&&before.body===d.body);}
 const parentPeer=obj("44bf9806233f2c435aaa6141effa6ace25301df5");
 ok("parent.closed_u16.source",parentPeer.selected.source.git_blob==="415e42db71dac99141e45d3bbb2c64a0eb60d336");
 ok("parent.closed_u16.audit",parentPeer.selected.full_audit.git_blob==="957d5456be3b0e18f9bb052854f0923464d8c889");
 ok("parent.closed_u16.source_only",parentPeer.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 for(const r of reproduction){ok("author."+r.stage+".executed_exact",r.whole_equal&&r.identity.git_blob===r.expected);const s=r.stage==="six"?816:r.stage==="seven"?484:460;ok("author."+r.stage+".count",r.counts.passed===s&&r.counts.failed===0);}
 const fail=checks.filter(x=>!x.pass);
 return {schema:"p196.agent295.q617-chain-independent-checks.v1",status:fail.length?"OBSERVER_OR_CANDIDATE_FINDING_REQUIRES_CLASSIFICATION":"PASS_EXECUTED_TEXT_API_COMPARISONS",checks,counts:{total:checks.length,passed:checks.length-fail.length,failed:fail.length,author_reproduced:1760,author_passed:1760},failures:fail,required_inputs:[...used].sort().map(p=>({git_blob:p,...H.ident(get(p))})),scope:"Source/API/DATA only; no Lean, host, provider proof/replay, reference mutation, fixture enumeration or prefix survey."};
};