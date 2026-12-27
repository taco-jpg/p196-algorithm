function reviewHigh17Twelfth(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();const checks=[];
 const ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});};for(const x of input.files)U.exactPin(x.raw,x.pin,x.role);
 const by=n=>input.files.find(x=>x.role===n).raw;
 for(const[role,arities]of[["point",[32,15,19]],["physical",[7,8,8,10,10]],["actual",[7,7,7,7,7,7]]]){
  const src=by(role+"_source"),audit=by(role+"_audit"),meta=JSON.parse(by(role+"_metadata")),ns=[...src.matchAll(/^theorem\s+(\S+)/gm)].map(x=>x[1]);
  ok(JSON.stringify(ns.map(n=>U.signature(src,n).names.length))===JSON.stringify(arities),role+" all public arities");
  for(let k=0;k<ns.length;k++){const s=U.signature(src,ns[k]);ok(audit.includes(ns[k]+" "+s.names.join(" ")),role+" fully applied audit "+ns[k]);ok(meta.endpoints[k].header===s.header,role+" complete statement "+ns[k]);}
  ok(!/\b(sorry|admit|native_decide|axiom|unsafe|by_contra)\b/.test(src.replace(/^#print axioms.*$/gm,"")),role+" no proof escape");
 }
 for(const role of["dpoint","fpoint","physical","actual"]){
  const bi=JSON.parse(by(role+"_input")),src=by(role==="dpoint"?"dpoint_source":role==="fpoint"?"point_source":role+"_source"),audit=by(role==="dpoint"?"dpoint_audit":role==="fpoint"?"point_audit":role+"_audit"),add="\n"+bi.declaration+"\n#print axioms "+bi.endpoint+"\n";
  ok(src===bi.parentSource.raw.replace("\nend "+bi.module+"\n",add+"\nend "+bi.module+"\n"),role+" exact whole source parent inverse");ok(audit.startsWith(bi.parentAudit.raw),role+" whole audit parent prefix");
 }
 const src=by("point_source"),d=U.signature(src,"two_nongrowing_zero_high_zero_bounds"),f=U.signature(src,"three_growing_one_nine_next_corridor");
 ok(d.names.join(",")==="d,u,r,N,i,hd,hu,hr,hi,hDNG,hUNG,hDU,hUR,hLow,hBack","D bound exact15 callers");
 ok(f.names.join(",")==="f,a,e,d,L,i,hf,ha,he,hRoom,hFG,hAG,hEG,hFA,hAE,hED,hCurrent,hNextLow,hDBounds","F corridor exact19 callers");
 for(const q of["F","A","E"])ok(src.includes("+9 at h"+q+"Next"),"F corridor normalized next atoms "+q);
 const dr=[];for(let x=0;x<=18;x++)for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++)for(let rb=0;rb<=1;rb++){
  if(Math.floor((x+db)/10)!==0)continue;const u=2*x+db-10*Math.floor(x/10);if(u<0||u>18||Math.floor((u+ub)/10)!==1)continue;
  const r=2*u+ub-10*(Math.floor(u/10)+1);if(r<0||r>18||Math.floor((r+rb)/10)!==0)continue;dr.push({d:x,u,r,db,ub,rb});
 }
 ok(dr.length>0&&dr.every(x=>x.d>=4&&x.d<=7&&x.u>=9&&x.u<=14),"all local two-NG rows satisfy bounds");
 ok(dr.filter(x=>x.d===4).every(x=>x.u===9&&x.r===9&&x.db===1&&x.ub===1&&x.rb===0),"D four exact boundary");
 ok(dr.filter(x=>x.d===7).every(x=>x.u===14&&x.db===0),"D seven exact boundary");
 const fr=[];for(const mode of[1,9])for(let fn=0;fn<=18;fn++)for(let fb2=0;fb2<=1;fb2++)for(let ab2=0;ab2<=1;ab2++)for(let eb2=0;eb2<=1;eb2++){
  const fi=mode,ai=mode===1?10:9,fb0=mode===1?0:1,ab0=mode===1?1:0,fb1=Math.floor((fn+fb2)/10);
  if(Math.floor((fi+fb1)/10)!==fb0)continue;
  const an=fn%10+fi+fb1-10*fb0;if(an<0||an>18)continue;const ab1=Math.floor((an+ab2)/10);
  if(Math.floor((ai+ab1)/10)!==ab0)continue;
  const en=(an+1)%10+ai+ab1-10*ab0;if(en<0||en>18)continue;const eb1=Math.floor((en+eb2)/10),dn=en%10+eb1;
  if(dn<4||dn>7)continue;
  fr.push({mode,fn,an,en,dn,fb1,ab1,eb1,flow:Math.floor(fn/10),alow:Math.floor((an+1)/10),elow:Math.floor(en/10)});
 }
 ok(fr.length>0&&fr.every(x=>x.an>=3&&x.an<=6&&x.an+1===x.dn&&x.ab1===0&&x.alow===0&&x.flow===x.fb1),"all local three-growing rows satisfy common correlations");
 ok(fr.filter(x=>x.mode===1).every(x=>((x.fn>=2&&x.fn<=5)||(x.fn>=11&&x.fn<=14))&&x.fn+2===x.dn+9*x.fb1&&x.en===x.dn&&x.eb1===0&&x.elow===0),"one arm exact F/E/carry correlations");
 ok(fr.filter(x=>x.mode===9).every(x=>x.fn>=13&&x.fn<=16&&x.fn===x.dn+9&&x.en===x.dn+9&&x.fb1===1&&x.eb1===1&&x.elow===1),"nine arm exact F/E/carry correlations");
 const p=U.decl(by("physical_source"),"high_seventeen_double_zero_twelfth_corridor");
 ok(p.includes("high_seventeen_double_zero_third_future_profiles"),"physical uses complete SAME preceding result");
 ok(p.includes("two_nongrowing_zero_high_zero_bounds")&&p.includes("three_growing_one_nine_next_corridor"),"physical applies both new exact suppliers");
 ok(p.includes("back_nine_step f L 10")&&p.includes("backCarry f L 10=backCarry f L 11"),"physical reflected F11 derived from SAME F10");
 ok(p.includes("hCurrent ⟨hFLow12,hALow12,hELow12⟩ ⟨hBounds.1,hBounds.2.1⟩"),"physical all three incoming lows and D range derived");
 const a=U.signature(by("actual_source"),"actual_high_seventeen_double_zero_twelfth_corridor"),ad=U.decl(by("actual_source"),"actual_high_seventeen_double_zero_twelfth_corridor");
 ok(a.names.join(",")==="t,W,f,ht,hf,hRoom,hPrefix","actual original seven callers");
 ok(a.returnType.includes("ff 12+2=d 12+9*backCarry ff W 12")&&a.returnType.includes("ff 12=d 12+9"),"actual F12 is SAME canonical paired column");
 for(const n of[7,8,10,11])ok(ad.includes("(hGuards "+n+" (by omega))"),"actual SAME future guard "+n);
 ok(ad.includes("have hRoom13 : 13≤W := hNextProfiles.1"),"actual width derived internally");
 return{schema:"p196-high17-twelfth-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:8,findings_detail:["The new Foundation15 bounds precisely the two-NG zero/high/zero inlet.","Foundation19 keeps all three original growing maps and exact branch correlations.","Every earlier public theorem and full audit is retained.","Physical low and reflected premises are derived from the same preceding result.","The F11 nine branch keeps its forced reflected F12 bit.","Actual F12 always means the same canonical paired word, with the original seven callers.","The same original palindrome supplies exactly guards7/8/10/11.","Local rows are supporting data only; no native compilation or orbit realization is asserted."],local_data:{status:"DATA_ONLY",two_nongrowing:dr,three_growing:fr},native:0,global_conclusion:false};
}