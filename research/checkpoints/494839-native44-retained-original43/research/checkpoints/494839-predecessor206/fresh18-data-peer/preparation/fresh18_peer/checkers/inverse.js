function checkFresh18Inverses(p,H){
 const out=[],ck=(id,pass,detail={})=>out.push({id,pass:!!pass,...detail}),pe=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
 const I=p.inverse.value,C=p.program.text,B=p.base.text,D=p.donor.text;
 ck("current_pin",pe(I.current,p.program.pin));ck("baseline_pin",pe(I.baseline,p.base.pin));ck("donor_pin",pe(I.late_mathematical_donor,p.donor.pin));
 ck("old_prefix",B.startsWith(I.old_prefix));ck("old_math",B.slice(I.old_prefix.length).startsWith(I.old_math));
 const at=(s,a,b,indices)=>{let t=s;for(const x of [...indices].reverse()){if(t.slice(x,x+a.length)!==a)throw Error("Exact offset mismatch");t=t.slice(0,x)+b+t.slice(x+a.length);}return t;};
 let tail=B.slice(I.old_prefix.length+I.old_math.length);
 I.post_edits.forEach((e,i)=>{ck("forward_count_"+i,e.before_offsets.length===e.count&&e.after_offsets.length===e.count);ck("forward_before_"+i,e.before_offsets.every(x=>tail.slice(x,x+e.before.length)===e.before));tail=at(tail,e.before,e.after,e.before_offsets);ck("forward_after_"+i,e.after_offsets.every(x=>tail.slice(x,x+e.after.length)===e.after));});
 ck("whole_forward",I.new_prefix+I.new_math+tail===C);
 [...I.post_edits].reverse().forEach((e,i)=>{ck("inverse_after_"+i,e.after_offsets.every(x=>tail.slice(x,x+e.after.length)===e.after));tail=at(tail,e.after,e.before,e.after_offsets);});
 ck("whole_inverse",I.old_prefix+I.old_math+tail===B);
 ck("math_in_donor",D.includes(I.new_math));ck("math_in_current",C.includes(I.new_math));ck("math2259_exact",I.math_pin.bytes===2259&&pe(H.pin(I.new_math),I.math_pin));
 let d=p.baseDriver.text;
 p.driverInverse.value.operations.forEach((e,i)=>{ck("driver_forward_unique_"+i,d.split(e.before).length===2);d=d.replace(e.before,e.after);});
 ck("driver_whole_forward",d===p.driver.text);
 [...p.driverInverse.value.operations].reverse().forEach((e,i)=>{ck("driver_inverse_unique_"+i,d.split(e.after).length===2);d=d.replace(e.after,e.before);});
 ck("driver_whole_inverse",d===p.baseDriver.text);
 ck("driver_current_pin",pe(p.driverInverse.value.current,p.driver.pin));ck("driver_baseline_pin",pe(p.driverInverse.value.baseline,p.baseDriver.pin));
 return {schema:"p196-fresh18-whole-source-inverse-peer-v1",checks:out,summary:{checks:out.length,pass:out.filter(x=>x.pass).length,fail:out.filter(x=>!x.pass).length},subject_evaluations:0};
}
