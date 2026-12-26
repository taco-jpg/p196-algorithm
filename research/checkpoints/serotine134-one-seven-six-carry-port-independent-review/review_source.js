function reviewOneSevenSix(I,H,P) {
  const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function ck(id,v,detail){checks.push({id,passed:!!v,detail});}
  function pin(r){const p=H(r.content);return p.bytes===r.pin.bytes&&p.sha256===r.pin.sha256&&p.git_blob===r.pin.git_blob;}
  function agrees(p,q){return p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob===(q.git_blob??q.git_blob_sha1);}
  for(const [key,r] of Object.entries(I.records))ck("input-pin:"+key,pin(r),"Complete immutable UTF-8 content rehashed.");
  const old=I.records.old_source.content,S=I.records.source.content,A=I.records.audit.content;
  const api=JSON.parse(I.records.api.content),reuse=JSON.parse(I.records.reuse.content),asm=JSON.parse(I.records.assembly.content),delta=JSON.parse(I.records.delta.content),hist=JSON.parse(I.records.history.content);
  const ds=P.declarations(S),ods=P.declarations(old),pub=ds.filter(x=>!x.private),au=P.auditExamples(A);
  const fqn=I.module+"."+I.endpoint,args=["k","W","d","hk","hcanon","hW","h0","h1","h2","hlow","hhigh"];
  const before="    by_contra hnot\n",after="    apply Decidable.byContradiction\n    intro hnot\n";
  ck("correction:unique",old.split(before).length===2&&S.split(after).length===2,"One exact compatibility site.");
  ck("correction:forward",old.replace(before,after)===S,"Whole-source forward replacement.");
  ck("correction:inverse",S.replace(after,before)===old,"Whole-source inverse recovery.");
  ck("correction:byte_delta",H(S).bytes-H(old).bytes===32,"Exact +32-byte change.");
  ck("correction:audit_exact",A===I.records.old_audit.content,"Literal full audit unchanged.");
  ck("correction:document_frames",delta.before_source===old&&delta.after_source===S&&delta.patches.length===1&&delta.patches[0].from===before&&delta.patches[0].to===after,"Actual documentary frames agree with both sources.");
  ck("correction:paired_origins",delta.original_pair===I.original_pair&&delta.current_pair===I.current_pair,"Historical and current paired origins retained.");
  ck("source:one_public",pub.length===1&&pub[0].name===I.endpoint,"One public endpoint.");
  ck("source:twelve_declarations",ds.length===12&&ds.filter(x=>x.private).length===11,"Eight copied and three new private declarations.");
  for(const d of ds){
    const od=ods.find(x=>x.name===d.name);
    ck("header-preserved:"+d.name,od&&od.raw_type===d.raw_type&&od.prefix===d.prefix,"Exact declaration header/type preservation.");
    if(d.private)ck("private-preserved:"+d.name,od?.whole===d.whole,"Every private declaration is unchanged by compatibility repair.");
  }
  ck("source:foundation_only",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]),"No pending source-provider import.");
  ck("source:namespace",S.includes("namespace "+I.module)&&S.includes("end "+I.module),"Correct source namespace.");
  ck("source:print_inside",S.indexOf("#print axioms "+fqn)>0&&S.indexOf("#print axioms "+fqn)<S.lastIndexOf("end "+I.module),"Axiom print inside the source namespace.");
  ck("source:no_escape",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\s|\baxiom\s|\bby_contra\b)/.test(S.replace(/^#print axioms.*$/gm,"")),"No unsupported compatibility tactic or proof escape in current source.");
  for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ck("option:"+opt,S.includes("set_option "+opt)&&A.includes("set_option "+opt),"Source/audit option preserved.");
  ck("api:arguments",eq(P.explicitArguments(pub[0].raw_type),args),"Eleven explicit arguments, including both current carry ports.");
  ck("api:literal_audit",au.length===1&&au[0].raw_type===pub[0].raw_type,"Raw complete source/audit types are byte-identical.");
  ck("api:application",au[0].body.trim()==="by\n  exact "+fqn+" "+args.join(" "),"Exact full imported application.");
  ck("api:axiom_command",A.includes("#print axioms "+fqn),"Audit prints the full current qualified name.");
  for(const key of ["source","source_origin"])ck("api:"+key,api[key].commit===I.current_pair&&api[key].path===I.records.source.path&&agrees(I.records.source.pin,api[key]),"Exact current source role.");
  for(const key of ["audit","audit_origin"])ck("api:"+key,api[key].commit===I.current_pair&&api[key].path===I.records.audit.path&&agrees(I.records.audit.pin,api[key]),"Exact current audit role.");
  for(const key of ["full_public_types","full_expanded_types"])ck("api-map:"+key,api[key][fqn]===pub[0].raw_type.trim(),"Complete trimmed map.");
  for(const key of ["raw_public_types","raw_expanded_types"])ck("api-map:"+key,api[key][fqn]===pub[0].raw_type,"Complete raw map.");
  ck("api:doc_argument_count",api.public_argument_counts[fqn]===11&&api.bindings[0].argument_count===11,"Author API argument counts match actual source.");
  ck("assembly:whole",asm.pieces.map(x=>x.text).join("")===S&&asm.exact_source===S&&asm.exact_full_audit===A,"Whole source and audit assembly.");
  ck("reuse:eight",reuse.donors.length===8&&asm.donor_count===8&&asm.new_private_declarations===3&&asm.new_public_declarations===1,"Exact donor/new declaration partition.");
  for(const d of reuse.donors){
    const input=I.records["donor:"+d.source.git_blob],nd=ds.find(x=>x.name===d.name),dd=P.declarations(input.content).find(x=>x.name===d.name);
    ck("donor-origin:"+d.name,input.commit===d.source.commit&&input.path===d.source.path&&agrees(input.pin,d.source),"Actual immutable donor source.");
    ck("donor-bytes:"+d.name,nd?.whole.trim()===d.text.trim()&&dd?.whole.trim()===d.text.trim()&&S.includes(d.text)&&input.content.includes(d.text),"Literal complete declaration text in both full sources; parser boundary blank lines ignored only for declaration delimiting.");
    ck("donor-pin:"+d.name,agrees(H(d.text),d.pin),"Full donor block identity.");
  }
  for(const [name,tie] of Object.entries(reuse.accepted_original_ties)){
    const saved=JSON.parse(I.records["accepted:"+name].content),m=saved.modules.find(x=>x.module===tie.module.module);
    ck("accepted-status:"+name,saved.status===tie.status&&saved.checks_passed===tie.checks_passed&&saved.checks_failed===0,"Saved prior acceptance text authenticated; no intake invocation.");
    ck("accepted-original:"+name,eq(saved.original,tie.original),"Original identity exact.");
    ck("accepted-module:"+name,eq(m,tie.module),"Complete author-copied module record equals actual saved receipt.");
    const matching=reuse.donors.filter(d=>d.origin===name);
    ck("accepted-source:"+name,matching.every(d=>m.source.sha256===d.source.sha256&&m.source.bytes===d.source.bytes&&m.source.git_blob===d.source.git_blob),"Accepted source bytes equal copied private donor source.");
  }
  const type=pub[0].raw_type,body=pub[0].body;
  const fields=["(hk : 0 < k)","(hW : 7 ≤ W)","(hlow :","(hhigh :","= [0, 0, 0, 0]","= [0, 0, 0, 1]","8 ≤ W ∧","Canonical (orbit 196 (k-1)) r L","Admissible L (columnSum r L) ∧ 7 ≤ L","carry (columnSum r L) L = 1 ∧ L+1 = W","nextWidth (columnSum r L) L = W","nextColumns (columnSum r L) L i = columnSum d W i","b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧ c ≤ b ∧ c ≤ h","[10, 6+9*b, 9*c]","= [0, 1, b, c]","= [1, b, c, h]"];
  fields.forEach((v,i)=>ck("actual-field:"+i,type.includes(v),v));
  ck("same:one_predecessor",body.split("actual_predecessor k W d").length===2,"Exactly one selected canonical witness.");
  ck("same:no_public_subst",!/\bsubst\b/.test(body),"No accidental width/witness elimination in the new public proof.");
  ck("width:both_current_cuts",body.includes("List.cons.inj hlow")&&body.includes("List.cons.inj hhigh"),"Both supplied current carry lists are projected.");
  ck("width:old_reflection",body.includes("have hsym := ha.2.2.2.1 2")&&body.includes("have hcenterIndex : L-1-2 = 3"),"SAME predecessor reflection at L=6.");
  ck("width:old_cut_identification",body.includes("have hcutIndex : L-3 = 3")&&body.includes("using hl3"),"SAME physical predecessor third carry.");
  ck("width:whole_join",body.includes("(hcols 3 (by omega)).symm.trans hout3"),"The selected predecessor's output is transported through its full column join.");
  ck("width:current_low",body.includes("change (columnSum d W 3 + carry (columnSum d W) 3)/10 = 0")&&body.includes("hcurrent3, hlow3"),"Current carry4 uses the supplied low3.");
  ck("width:current_high",body.includes("have hcurrentIndex : W-3 = 4")&&body.includes("using hhigh3"),"The supplied reflected3 equals current carry4.");
  ck("third:all_correlations",ds.find(x=>x.name==="one_seven_six_third_scalar").raw_type.includes("x = 9*c ∧ c ≤ b ∧ c ≤ h ∧ (x+b)/10 = c"),"All actual carry correlations retained.");
  ck("third:explicit_conjunction",ds.find(x=>x.name==="one_seven_six_third_scalar").body.includes("refine ⟨?_, ?_, ?_, ?_⟩"),"Four conclusions explicitly constructed.");
  ck("history:three_arms",eq(hist.retained_bit_arms.map(x=>[x.b,x.c]),[[0,0],[1,0],[1,1]])&&hist.no_bare_one_seven_six_exclusion===true,"All three symbolic arms; no prefix-only exclusion.");
  ck("publication:repair_path",I.comparisons.compatibility.files.length===1&&I.comparisons.compatibility.files[0].status==="modified"&&(I.comparisons.compatibility.files[0].filename??I.comparisons.compatibility.files[0].path)===I.records.source.path,"Only source compatibility site changed in the repair commit.");
  ck("publication:docs",I.comparisons.documents.files.length===16&&I.comparisons.documents.files.every(f=>f.status==="added"),"Sixteen documentary additions only.");
  ck("publication:receipt",I.comparisons.receipt.files.length===1&&I.comparisons.receipt.files[0].status==="added","Receipt-only final child.");
  ck("operations:zero",Object.values(I.operations).every(v=>v===0),"No native/original/binary/intake/validator/ref/census action.");
  const failed=checks.filter(x=>!x.passed);
  return {schema:"p196-independent-source-static-check-v1",passed:checks.length-failed.length,failed:failed.length,checks,raw_type:pub[0].raw_type,full_type:pub[0].raw_type.trim(),argument_order:args,type_pin:H(pub[0].raw_type),trimmed_type_pin:H(pub[0].raw_type.trim()),source_pin:H(S),audit_pin:H(A)};
}
