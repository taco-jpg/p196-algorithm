function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

function guard11FreezeChecks(q,H){
 const rows=[],c=(label,pass)=>rows.push({label,pass:!!pass}),eq=H.equal,pin=H.textPin;
 const f=JSON.parse(q.freeze_inverse.raw),it=JSON.parse(q.interface.raw);
 c("five Root changes",f.changes.length===5);
 c("freeze exact reviewed interface",eq(f.interface,q.interface.pin));
 const expectedRoles=["authority","controller","workflow"];
 c("three complete frozen artifacts",eq(f.subjects.map(s=>s.role),expectedRoles));
 for(const s of f.subjects){
  const old=q[s.role],cur=q["frozen_"+s.role];
  c(s.role+" before full pin",eq(pin(s.before.source_text),s.before.source)&&eq(s.before.source,old.pin));
  c(s.role+" after full pin",eq(pin(s.after.source_text),s.after.source)&&eq(s.after.source,cur.pin));
  c(s.role+" exact remote before",old.raw===s.before.source_text);
  c(s.role+" exact remote after",cur.raw===s.after.source_text);
 }
 const beforeA=JSON.parse(q.authority.raw),afterA=JSON.parse(q.frozen_authority.raw);
 const clone=JSON.parse(JSON.stringify(beforeA));clone.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";clone.execution_authorized=true;
 c("authority exact two fields",eq(clone,afterA));
 c("authority exact serialized bytes",JSON.stringify(clone,null,2)+"\n"===q.frozen_authority.raw);
 const reverted=JSON.parse(JSON.stringify(afterA));reverted.status=beforeA.status;reverted.execution_authorized=beforeA.execution_authorized;
 c("authority exact reverse bytes",JSON.stringify(reverted,null,2)+"\n"===q.authority.raw);
 function replaceAssignment(s,name,before,after){
  const re=new RegExp("^(\\s*)"+name+"=(.*)$","gm"),ms=[...s.matchAll(re)];
  c("unique freeze assignment "+name,ms.length===1);
  if(ms.length!==1)return s;
  c("exact before freeze assignment "+name,eq(JSON.parse(ms[0][2]),before));
  return s.slice(0,ms[0].index)+ms[0][1]+name+"="+JSON.stringify(after)+s.slice(ms[0].index+ms[0][0].length);
 }
 let code=replaceAssignment(q.controller.raw,"PLAN_STATUS","DISABLED_PENDING_ROOT_FREEZE","ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");
 code=replaceAssignment(code,"AUTHORITY_PIN",q.authority.pin,q.frozen_authority.pin);
 c("Root controller whole two-assignment freeze",code===q.frozen_controller.raw);
 let rev=replaceAssignment(q.frozen_controller.raw,"AUTHORITY_PIN",q.frozen_authority.pin,q.authority.pin);
 rev=replaceAssignment(rev,"PLAN_STATUS","ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE","DISABLED_PENDING_ROOT_FREEZE");
 c("Root controller whole reverse",rev===q.controller.raw);
 let workflow=replaceAssignment(q.workflow.raw,"CONTROLLER_PIN",q.controller.pin,q.frozen_controller.pin);
 c("Root workflow whole one-pin freeze",workflow===q.frozen_workflow.raw);
 let wfRev=replaceAssignment(q.frozen_workflow.raw,"CONTROLLER_PIN",q.frozen_controller.pin,q.controller.pin);
 c("Root workflow whole reverse",wfRev===q.workflow.raw);
 const split=s=>{const x=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(x.map((r,i)=>[r[1],s.slice(r.index,i+1<x.length?x[i+1].index:s.indexOf('\nif __name__',r.index)>=0?s.indexOf('\nif __name__',r.index):s.length)]));};
 const a=split(q.controller.raw),b=split(q.frozen_controller.raw);
 for(const n of Object.keys(a))c("frozen literal function "+n,a[n]===b[n]);
 c("all33 frozen functions",Object.keys(a).length===33&&Object.keys(b).length===33);
 const expected=[
 {artifact:"authority",path:["status"],before:"DISABLED_PENDING_ROOT_FREEZE",after:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"},
 {artifact:"authority",path:["execution_authorized"],before:false,after:true},
 {artifact:"controller",assignment:"PLAN_STATUS",before:"DISABLED_PENDING_ROOT_FREEZE",after:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"},
 {artifact:"controller",assignment:"AUTHORITY_PIN",before:q.authority.pin,after:q.frozen_authority.pin},
 {artifact:"workflow",assignment:"CONTROLLER_PIN",before:q.controller.pin,after:q.frozen_controller.pin}];
 c("complete five change descriptors",eq(f.changes,expected));
 for(const k of ["manifest","selection","source_ids","new_guard_source_ids","limits","counts","source_reviews","current_dependency_bindings","guard10_restoration"])c("frozen authority retained "+k,eq(beforeA[k],afterA[k]));
 c("same fixed source/driver and manifest pins",eq(beforeA.manifest,q.manifest.pin)&&eq(afterA.manifest,q.manifest.pin)&&eq(beforeA.selection,q.selection.pin)&&eq(afterA.selection,q.selection.pin));
 c("activation still Root-only exact child",eq(it.root_activation.child_changes_exactly,["research/checkpoints/494839-original-guard11/ACTIVATE.json"])&&it.root_activation.automatic_retry_allowed===false);
 return {schema:"P196_GUARD11_INDEPENDENT_ROOT_FREEZE_CHECKS_V1",comparison_count:rows.length,checks:rows,open_findings:rows.filter(r=>!r.pass),controller_execution:0,source_execution:0,ref_actions:0};
}
