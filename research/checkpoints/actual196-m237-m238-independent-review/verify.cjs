"use strict";
const fs=require("node:fs");
const crypto=require("node:crypto");
const H=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const verify=function verify(i,H){
const c=[],put=(name,pass,detail)=>c.push({name,pass,detail:detail??null});
const compact=x=>JSON.stringify(x),pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
put("source_integrity",pinEq(H(i.source_body),i.metadata.source));
put("audit_integrity",pinEq(H(i.audit_body),i.metadata.audit));
put("imports_exact",compact([...i.source_body.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===compact(i.metadata.imports));
put("autoImplicit_false",i.source_body.includes("set_option autoImplicit false")&&i.audit_body.includes("set_option autoImplicit false"));
put("Elab_async_false",i.source_body.includes("set_option Elab.async false")&&i.audit_body.includes("set_option Elab.async false"));
put("no_untrusted_proof_construct",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\s/m.test(i.source_body+"\n"+i.audit_body));
for(const e of i.endpoints){put("full_type:"+e.name,e.full_type_exact&&i.audit_body.includes(e.audit_type));put("all_explicit_callers:"+e.name,i.audit_body.includes("exact "+e.call)&&e.call.split(/\s+/).length-1===e.argument_count);}
for(const h of i.supplier_hash_checks)put("whole_supplier_source:"+h.module,h.pass&&pinEq(h.actual,h.expected));
put("literal_parent_recovered",i.parent_recovery.pass&&i.parent_recovery.recovered===i.parent_recovery.parent);
for(const x of i.required_source_spans)put("required_source_span:"+x.name,i.source_body.includes(x.value));
const carry=(a,x)=>Math.floor((a+x)/10),digit=(a,x)=>(a+x)%10;
function ng(p,x,y){if(!p.length)return [[]];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(a,z)===y&&p[0]===digit(a,x)+digit(a,z))for(const tail of ng(p.slice(1),carry(a,x),z))out.push([a,...tail]);return out;}
function gt(p,a,x,y){if(!p.length)return [0,1].some(z=>carry(a,z)===y)?[[]]:[];const out=[];for(let b=0;b<19;b++)for(let z=0;z<2;z++)if(carry(a,z)===y&&p[0]===digit(b,x)+digit(a,z))for(const tail of gt(p.slice(1),b,carry(b,x),z))out.push([b,...tail]);return out;}
function pred(p){const f=ng(p,0,0).filter(s=>s[0]>0);if(p.length&&p[0]>0&&p[0]<=10){const a=p[0]<=9?p[0]+9:9;for(const tail of gt(p.slice(1),a,carry(a,0),1))f.push([a,...tail]);}return f;}
if(i.id==="M237"){
let countN=0,countG=0,failN=0,failG=0;
for(let a=0;a<2;a++)for(let u=0;u<2;u++)for(let x=0;x<=18;x++)for(let out=0;out<2;out++)for(let back=0;back<2;back++)if(out===carry(x,1)&&1-a===carry(x,back)&&1+5*u+10*(out+1-a)===2*x+1+back){countN++;if(!(x===Math.max(10-10*a,0)+2*u&&out===1-a&&back===u))failN++;}
for(let b=0;b<2;b++)for(let h=0;h<2;h++)for(let u=0;u<2;u++)for(let x=0;x<=18;x++)for(let e=0;e<2;e++){const out=carry(x,b);if(h===carry(x,e)&&1+5*u===digit(x,b)+digit(3+9*b,h)){countG++;if(!(u===1&&x===3+9*h&&out===h))failG++;}}
put("NG_scalar_exhaustion",countN===4&&failN===0,{satisfying_rows:countN,failures:failN});
put("G_scalar_exhaustion",countG===8&&failG===0,{satisfying_rows:countG,failures:failG});
}else{
for(let n=0;n<i.inverse_rows.length;n++){const r=i.inverse_rows[n];put("exact_inverse:"+n,compact(pred(r.target))===compact(r.expected));}
for(let n=0;n<i.port_rows.length;n++){const r=i.port_rows[n],l=[0];for(const x of r.source)l.push(carry(x,l[l.length-1]));
let reverse=true;for(let j=1;j<r.hi.length-1;j++)if(r.hi[j]!==carry(r.source[j],r.hi[j+1]))reverse=false;
const emitted=r.out===null?null:r.hi[0]===0?digit(r.source[3],l[3])+digit(r.source[3],r.hi[4]):digit(r.source[3],l[3])+digit(r.source[2],r.hi[3]);
put("physical_ports:"+n,compact(l)===compact(r.lo)&&reverse&&(r.out===null||emitted===r.out));
}
let cases=0,fail=0;for(let x=0;x<=18;x++)for(let e=0;e<2;e++)for(let n=0;n<2;n++)for(let u=0;u<2;u++){const y=digit(x,1)+9;if(carry(x,e)===0&&carry(y,n)===u){cases++;if(!(x+e<=9&&(u!==0||(x===9&&y===9&&e===0))))fail++;}}
put("oldest_fifth_admissible_scalar_diagnostic",fail===0,{satisfying_rows:cases,failures:fail,qualification:"Finite diagnostic only; unbounded Nat statement remains in source oldest_fifth_scalar."});
}
return{schema:"p196-focused-source-review-checks-v1",id:i.id,status:c.every(x=>x.pass)?"SOURCE_CHECKS_PASS_NATIVE_PENDING":"SOURCE_REVIEW_OBJECTION",checks_passed:c.filter(x=>x.pass).length,checks_failed:c.filter(x=>!x.pass).length,checks:c,native_executions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0};
};
module.exports={verify,H};
if(require.main===module){const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));const result=verify(input,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");process.exitCode=result.checks_failed?1:0;}
