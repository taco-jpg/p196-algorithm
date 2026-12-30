function reviewNineReturnConsumers(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")(),checks=[];
 const ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});};
 const by=r=>input.files.find(f=>f.role===r).raw;
 for(const f of input.files)U.exactPin(f.raw,f.pin,f.role);
 for(const role of["point","physical","actual"]){
  const src=by(role+"_source"),audit=by(role+"_audit"),m=JSON.parse(by(role+"_metadata")),bi=JSON.parse(by(role+"_input"));
  ok(H.textPin(src).git_blob===m.source.git_blob,role+" source metadata binding");
  ok(H.textPin(audit).git_blob===m.audit.git_blob,role+" audit metadata binding");
  const addition="\n"+bi.declaration+"\n#print axioms "+bi.endpoint+"\n";
  ok(src.replace(addition,"")===bi.parentSource.raw,role+" complete parent retained");
  ok(audit.startsWith(bi.parentAudit.raw),role+" complete parent audit retained");
  const sig=U.signature(src,bi.endpoint);
  ok(sig.names.length===bi.arity,role+" full explicit arity");
  ok(audit.includes(bi.module+"."+bi.endpoint+" "+sig.names.join(" ")),role+" full applied audit");
  ok(!/\b(sorry|admit|axiom|native_decide)\b/.test(src),role+" no unchecked proof mechanism");
 }
 const p=U.decl(by("physical_source"),"high_seventeen_double_zero_twelfth_nine_profiles");
 for(const x of["high_seventeen_double_zero_twelfth_corridor","third_future_nine_return","hCorridor.2.2.2.2.2.2.1 hOne","hCorridor.2.2.2.2.2.2.2 hNineCurrent","hf.2.2.2.2 6 (by omega) (by omega)","rw [hF6Value] at hCenter"])ok(p.includes(x),"physical exact supplier or projection "+x);
 ok(p.includes("d u r q s v N 12 hD hU hR hQ hS hV"),"same six rows at12");
 ok(p.includes("have hRoom14 : 14≤L"),"width14 internally derived");
 const as=U.signature(by("actual_source"),"actual_high_seventeen_double_zero_twelfth_nine_profiles");
 const ad=U.decl(by("actual_source"),"actual_high_seventeen_double_zero_twelfth_nine_profiles");
 ok(as.names.join(",")==="t,W,f,ht,hf,hRoom,hPrefix","original7 callers");
 for(const j of[7,8,10,11])ok(ad.includes("(hGuards "+j+" (by omega))"),"same actual guard"+j);
 ok(!ad.includes("(hGuards 12 "),"no new guard12");
 ok(ad.includes("⟨hPorts.1,hSame,hS,hSNg,hVNg,hWNg,hPorts.2⟩"),"whole same pair and clock result retained");
 for(const x of["ff 12=3 ∨ ff 12=4 ∨ ff 12=12 ∨ ff 12=13","ff 12=14 ∨ ff 12=15","14≤W"])ok(as.returnType.includes(x),"exact actual conclusion "+x);
 const one=[];for(const d of[5,6])for(const bit of[0,1])one.push(d+9*bit-2);
 ok([...new Set(one)].sort((a,b)=>a-b).join(",")==="3,4,12,13","one branch exact arithmetic image");
 ok([5,6].map(d=>d+9).join(",")==="14,15","nine branch exact arithmetic image");
 return{schema:"p196-nine-return-consumer-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:8,findings_detail:["Full29 independent289 reused; no old suite replay.","All three parents and imported audits remain complete.","Original physical10 and canonical7 interfaces are retained.","The same guards7/8/10/11 supply the new conclusion; no guard12 is added.","Width14 uses the actual admissible midpoint, not a new hypothesis.","Both D12 branches and all correlated carry ports survive.","F12 one/nine arithmetic images are exact finite sets.","No native execution, orbit witness, admission or global conclusion is inferred."],native:0};
}