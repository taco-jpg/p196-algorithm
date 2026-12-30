function reviewHigh17Thirteenth(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")(),checks=[];
 const ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});},by=r=>input.files.find(x=>x.role===r).raw;
 for(const f of input.files)U.exactPin(f.raw,f.pin,f.role);
 for(const role of["forward","growing","physical","actual"]){
  const src=by(role+"_source"),audit=by(role+"_audit"),m=JSON.parse(by(role+"_metadata")),bi=JSON.parse(by(role+"_input"));
  ok(H.textPin(src).git_blob===m.source.git_blob,role+" source exact");
  ok(H.textPin(audit).git_blob===m.audit.git_blob,role+" audit exact");
  ok(src.replace("\n"+bi.declaration+"\n#print axioms "+bi.endpoint+"\n","")===bi.parentSource.raw,role+" whole parent");
  ok(audit.startsWith(bi.parentAudit.raw),role+" whole audit parent");
  const sig=U.signature(src,bi.endpoint);
  ok(sig.names.length===bi.arity,role+" explicit arity");
  ok(audit.includes(bi.module+"."+bi.endpoint+" "+sig.names.join(" ")),role+" full application");
  ok(!/\b(sorry|admit|axiom|native_decide)\b/.test(src),role+" no unchecked mechanism");
 }
 const fs=U.signature(by("forward_source"),"third_future_after_nine_profiles");
 ok(fs.names.join(",")==="d,u,r,q,s,v,N,i,hd,hu,hr,hq,hs,hv,hi,hRoom,hDNG,hUNG,hRNG,hQG,hSNG,hDU,hUR,hRQ,hQS,hSV,hLow,hBack,hMode,hResidue","forward exact30");
 const gr=U.signature(by("growing_source"),"three_growing_fourteen_fifteen_next_corridor");
 ok(gr.names.length===20,"growing full20");
 for(const x of["backCarry a (L+1) (i+1)=0","backCarry e (L+2) (i+1)=1","f (i+1)+5=d (i+1)+9*backCarry f L (i+1)","f (i+1)+8=d (i+1)+9*backCarry f L (i+1)"])ok(gr.returnType.includes(x),"exact growing correlation "+x);
 const p=U.decl(by("physical_source"),"high_seventeen_double_zero_thirteenth_nine_corridor");
 for(const x of["hOld.1.2.2","hOld.2.1","hOld.2.2.2 hF11Nine","hCorridor.2.2.2.2.2.2.2 hF11Nine","hForward.2.2.2.2.2.1","hForward.2.2.2.2.2.2"])ok(p.includes(x),"exact retained port projection "+x);
 for(const x of["rw [hSMirror13,hVMirror13] at hGuard13","have hSLow13 : carry s 13=1","third_future_after_nine_profiles","three_growing_fourteen_fifteen_next_corridor"])ok(p.includes(x),"physical same-frame application "+x);
 const a=U.signature(by("actual_source"),"actual_high_seventeen_double_zero_thirteenth_nine_corridor"),ad=U.decl(by("actual_source"),"actual_high_seventeen_double_zero_thirteenth_nine_corridor");
 ok(a.names.join(",")==="t,W,f,ht,hf,hRoom,hPrefix","original7 unchanged");
 for(const j of[7,8,10,11,13])ok(ad.includes("(hGuards "+j+" (by omega))"),"actual same future guard"+j);
 ok(ad.includes("hSNg hVNg hWNg hPal"),"all three actual nongrowth clocks");
 ok(ad.includes("exact ⟨hRoom14,hSame,hS,hSNg,hVNg,hWNg,hPorts⟩"),"whole iterPairs and port records");
 const rows=JSON.parse(by("forward_data")).rows,grows=JSON.parse(by("growing_data")).rows;
 ok(rows.length===14,"supporting forward14 rows");
 ok(rows.every(r=>r.v===9&&(r.s===4||r.s===9)&&r.after_back[4]===0&&r.after_back[5]===0),"all forward rows common conclusions");
 ok(rows.filter(r=>r.mode===5).every(r=>r.d>=7&&r.d<=9),"D12five forward bounds");
 ok(rows.filter(r=>r.mode===6).every(r=>r.d>=10&&r.d<=11),"D12six forward bounds");
 ok(grows.length===64,"supporting growing64 rows");
 for(const mode of[14,15]){
  const set=[...new Set(grows.filter(r=>r.mode===mode).map(r=>r.f))].sort((a,b)=>a-b).join(",");
  ok(set===(mode===14?"2,3,4,11,12,13":"2,3,11,12"),"exact F13 image mode"+mode);
 }
 ok(grows.every(r=>r.back[1]===0&&r.back[2]===1&&r.after_low[1]===0&&r.after_low[2]===1),"growing correlated carries");
 return{schema:"p196-high17-thirteenth-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:9,findings_detail:["Foundation full30 keeps all five maps and both exact incoming modes.","Seven correlated forward profiles retain actual following bits.","The following Q reflected carry remains unselected.","Foundation full20 retains every growing clock and both input modes.","Physical guard13 is normalized to the following reflected carry index.","The prior one/nine record is retained, with the new result restricted explicitly to F11nine.","Canonical full7 callers are unchanged; all five guards come from the same future palindrome.","F13 finite sets preserve the D/A/E correlations needed for the older intersection.","Local rows support the source argument only; native, admission and global P196 conclusion remain absent."],native:0};
}