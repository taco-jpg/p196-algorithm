function reviewFoundation48Repair(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const checks=[];const findings=[];
 function check(name,ok){if(!ok)throw Error(name);checks.push({name,ok:true});}
 for(const [name,f]of Object.entries(input.files)){const p=H.textPin(f.raw);check(name+" exact whole identity",p.git_blob===f.pin.git_blob&&p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256);}
 const o=input.files.old_source.raw,n=input.files.new_source.raw;
 const c=JSON.parse(input.files.correction.raw);
 let f=o,b=n;
 for(const x of c.changes){check("forward unique region",f.split(x.before).length===2);f=f.replace(x.before,x.after);}
 for(const x of c.changes.slice().reverse()){check("inverse unique region",b.split(x.after).length===2);b=b.replace(x.after,x.before);}
 check("whole forward source",f===n);check("whole inverse predecessor",b===o);
 for(const[name,arity]of[["after_fifteen_nine_small_d",29],["three_growing_six_fifteen_lower",19]]){
  const a=U.signature(o,name),z=U.signature(n,name);
  check(name+" complete header unchanged",a.header===z.header);check(name+" original full arity",z.names.length===arity);
 }
 check("imported audit unchanged",input.files.old_audit.raw===input.files.new_audit.raw);
 for(const name of ["back_bit","growing_balance","nongrowing_balance","column_constraints"])check("accepted-template helper unchanged "+name,U.decl(o,name)===U.decl(n,name));
 check("Foundation-only import",JSON.stringify(n.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 check("no prohibited proof escapes",!/\b(sorry|admit|native_decide|unsafe)\b|\baxiom\s/.test(n));
 check("exact two public declarations",(n.match(/^theorem /gm)||[]).length===2);
 check("private small scalar deductions",(n.match(/^private theorem narrow_/gm)||[]).length===19);
 const one=U.decl(n,"after_fifteen_nine_small_d"),two=U.decl(n,"three_growing_six_fifteen_lower");
 check("first arithmetic composition has no whole-context omega",!one.slice(one.indexOf("  rcases hLow")).includes("omega"));
 check("second arithmetic composition has no whole-context omega",!two.slice(two.indexOf("  have hABackNext")).includes("omega"));
 const fail=JSON.parse(input.files.failure_result.raw);
 check("preserved actual timeout",fail.results.length===1&&fail.results[0].exit_code===-9&&fail.results[0].elapsed_seconds===179.86227541699918);
 check("no prior object admission",Object.keys(fail.objects).length===0&&fail.native_calls===1);
 const counts={sv_cases:0,sv_finish:0,q_cases:0,r3:0,r12:0,u11:0,u15:0,d5:0,d7:0,growing_lower:0,e_finish:0};
 for(let s=0;s<=9;s++)for(let v=0;v<=9;v++)for(let sn=0;sn<=1;sn++)for(let sb=0;sb<=9;sb++)for(let vb=0;vb<=9;vb++){
  if(s+sb<=9&&v+vb<=9&&10*sn<=s+1&&s+1<=10*sn+9&&v+10*sn===2*s+1+sb){if(!(s<=4||s===9))throw Error("sv cases counterexample");counts.sv_cases++;}
  if(s===9&&9+sb<=9&&v+vb<=9&&v+10*sn===19+sb)for(let vn=0;vn<=1;vn++)if(10*vn<=v+1&&v+1<=10*vn+9){if(!(v===9&&sb===0&&vb===0&&sn===1&&vn===1))throw Error("sv finish counterexample");counts.sv_finish++;}
 }
 for(let q=0;q<=19;q++)for(let z=0;z<=1;z++)for(let bq=0;bq<=1;bq++)for(let bn=0;bn<=1;bn++)if(10*bq<=q+bn&&q+bn<=10*bq+9&&9+10*(z+1)===q+16+bq){if(!((q===3&&bq===0&&z===0)||(q===12&&bq===1&&z===1)))throw Error("q cases counterexample");counts.q_cases++;}
 for(const[q,w,bwant,key]of[[3,11,0,"r3"],[12,15,1,"r12"]])for(let r=0;r<=19;r++)for(let z=0;z<=1;z++)for(let br=0;br<=1;br++)if(10<=r+br&&r+1<=10*z+9&&q+10*(z+1)===2*r+1+br){if(!(r===w&&z===1&&br===bwant))throw Error(key+" counterexample");counts[key]++;}
 for(const[r,w,key]of[[11,5,"u11"],[15,7,"u15"]])for(let u=0;u<=9;u++)for(let z=0;z<=2;z++)for(let bu=0;bu<=1;bu++)if(u+bu<=9&&r+10*z===2*u+1+bu){if(!(u===w&&z===0&&bu===0))throw Error(key+" counterexample");counts[key]++;}
 for(const[u,w,key]of[[5,2,"d5"],[7,3,"d7"]])for(let d=0;d<=9;d++)for(let z=0;z<=1;z++)for(let bd=0;bd<=1;bd++)if(d+bd<=9&&10*z<=d&&u+10*z===2*d+bd){if(!(d===w&&z===0&&bd===1))throw Error(key+" counterexample");counts[key]++;}
 for(let x=0;x<=18;x++)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++)for(let bq=0;bq<=1;bq++)for(const[p,l,pb]of[[6,0,0],[15,1,1]])if(a+10*(z+pb)===x+p+l+bq&&10*z<=x+l){if(a<5)throw Error("growing lower counterexample");counts.growing_lower++;}
 for(let a=5;a<=9;a++){const e=a+9;for(let d=0;d<=18;d++)for(let z=0;z<=1;z++)for(let bq=0;bq<=1;bq++)for(let bn=0;bn<=1;bn++)if(e+1<=10*z+9&&e+bn<=10*bq+9&&d+10*(z+1)===e+14+bq){if(!(d>=9&&a+4===d&&bq===1&&z===1))throw Error("e finish counterexample");counts.e_finish++;}}
 for(const[k,v]of Object.entries(counts))check("nonvacuous bounded scalar sample "+k,v>0);
 findings.push("The native timeout and179.86227541699918s original active cost are retained without reinterpreting source checks as compilation.");
 findings.push("Exact full29/19 statements, imported audit and literal original helper declarations are unchanged.");
 findings.push("Nineteen private scalar lemmas replace repeated large-context arithmetic; public conclusions use explicit conjunction construction.");
 findings.push("Index bounds are cached before assembling column constraints.");
 findings.push("Bounded scalar samples are supplementary DATA, not a proof of the generic statements.");
 findings.push("No accepted Foundation reproof, original-provider intake, native retry, ref mutation or whole P196 conclusion.");
 return {schema:"p196-foundation48-proof-repair-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,findings,scalar_samples:counts,source:input.files.new_source.pin,audit:input.files.new_audit.pin,prior_native_seconds:179.86227541699918,new_native_calls:0};
}