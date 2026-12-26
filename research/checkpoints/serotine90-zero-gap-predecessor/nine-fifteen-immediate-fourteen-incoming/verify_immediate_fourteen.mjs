export function verifyImmediateFourteenSource(input){
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);


 const checks=[],add=(name,ok,details)=>{if(!ok)throw Error(name);checks.push({name,pass:true,details});},norm=s=>s.replace(/\s+/g," ").trim();
 const idx=input.index,inv=input.inverse,api=input.api;
 const roles={generic_source:input.generic,actual_source:input.actual,full_types:input.types,full_api:input.apiText,generic_full_audit:input.genericAudit,actual_full_audit:input.actualAudit};
 add("all six selected source/type/API/audit Git identities",Object.entries(roles).every(([r,s])=>git(s)===idx.files[r].git_blob),{});
 add("exact accepted helper/Foundation and retained parent identities",git(input.helper)==="5eb75bbe2670f295cb76794dee91ab509b3e4e88"&&git(input.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&git(input.parent)==="cb8d823a65bccd3d6668d604b71ee0d2e8c24780"&&git(input.branch)==="76ef6652cc6f6a71e9bd8000e73cde0c3d58c9a0",{});
 const sources=[input.generic,input.actual],audits=[input.genericAudit,input.actualAudit],apis=[api.generic,api.actual];
 const creation=[];
 inv.source_creations.forEach((h,i)=>{add("whole source creation/inverse "+h.path,h.before===""&&h.after===sources[i]&&git(h.after)===h.selected_git_blob,{source:h.selected_git_blob,bytes:bytes(h.after).length});creation.push({before:git(""),after:h.selected_git_blob,full_forward:true,full_inverse:true});});
 inv.audit_creations.forEach((h,i)=>add("whole imported audit creation/inverse "+i,h.before===""&&h.after===audits[i]&&git(h.after)===h.selected_git_blob,{audit:h.selected_git_blob}));
 add("inverse embeds exact complete API object",JSON.stringify(inv.public_api)===JSON.stringify(api),{});
 let h=inv.full_actual_header_before;
 for(const s of inv.exact_actual_header_stages){if(h.slice(s.position,s.position+s.before.length)!==s.before)throw Error("header forward");h=h.slice(0,s.position)+s.after+h.slice(s.position+s.before.length);}
 add("complete actual header forward",h===inv.full_actual_header_after&&input.actual.includes(h)&&input.parent.includes(inv.full_actual_header_before),{stages:inv.exact_actual_header_stages.length});
 for(const s of [...inv.exact_actual_header_stages].reverse()){if(h.slice(s.position,s.position+s.after.length)!==s.after)throw Error("header inverse");h=h.slice(0,s.position)+s.before+h.slice(s.position+s.after.length);}
 add("complete actual header inverse",h===inv.full_actual_header_before,{});
 function binderNames(header){let s=header.replace(/^theorem\s+\S+\s*/,""),pos=0,ns=[];while(pos<s.length){while(/\s/.test(s[pos]||"")&&pos<s.length)pos++;if(s[pos]===":")break;const open=s[pos],close={"(":")","{":"}","[":"]"}[open];if(!close)throw Error("binder");let d=1,j=pos+1;for(;j<s.length&&d;j++){if(s[j]===open)d++;else if(s[j]===close)d--;}const body=s.slice(pos+1,j-1);if(open==="(")ns.push(...body.slice(0,body.indexOf(":")).trim().split(/\s+/));pos=j;}return ns;}
 const headers=apis.map((a,i)=>{const at=sources[i].indexOf("theorem "+a.endpoint),end=sources[i].indexOf(":=",at);return sources[i].slice(at,end).trim();});
 add("both full9/12 API headers byte-exact",apis.every((a,i)=>a.full_type===headers[i]&&binderNames(headers[i]).length===a.explicit_arguments&&JSON.stringify(binderNames(headers[i]))===JSON.stringify(a.argument_names)),{arguments:apis.map(a=>a.explicit_arguments)});
 add("complete standalone type file retains both headers",headers.every(h=>input.types.includes(h)),{});
 add("full imported examples reproduce exact types",audits.every((s,i)=>{const at=s.indexOf("example"),end=s.indexOf(":=",at);return norm(s.slice(at,end))===norm(headers[i].replace(/^theorem\s+\S+/,"example"));}),{});
 add("full imported examples pass all21 arguments in order",audits.every((s,i)=>norm(s).includes("exact "+apis[i].endpoint+" "+apis[i].argument_names.join(" "))),{});
 add("one complete source/audit axiom print per endpoint",apis.every((a,i)=>[sources[i],audits[i]].every(s=>{const p=[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].split(".").at(-1));return p.length===1&&p[0]===a.endpoint;})),{});
 const imports=s=>[...s.matchAll(/^import\s+(.+)$/gm)].map(x=>x[1]);
 add("generic imports accepted ordinary helper module only",JSON.stringify(imports(input.generic))===JSON.stringify([api.generic.direct_import.module]),{});
 add("actual imports parent plus new generic exactly",JSON.stringify(imports(input.actual))===JSON.stringify(api.actual.direct_imports.map(x=>x.module)),{});
 const names=s=>s.split(",").map(x=>x.trim()).filter(Boolean);
 const got=/obtain ⟨(hk77[\s\S]*?)⟩ :=\n\s*actual196_residual_nongrowing_b_bounded_incoming_support/.exec(input.actual);
 const put=/refine ⟨(hk77[\s\S]*?), \?_⟩/.exec(input.actual),g=names(got[1]),p=names(put[1]);
 add("all83 parent bindings preserved verbatim and in order",g.length===83&&JSON.stringify(g)===JSON.stringify(p)&&JSON.stringify(g)===JSON.stringify(api.actual.retained_bindings.complete),{bindings:g});
 add("sole parent call uses original12 caller arguments",input.actual.split("actual196_residual_nongrowing_b_bounded_incoming_support").length-1===1&&input.actual.includes("k d p L j hcan hrep hj hgeom hhead hNines hTail"),{});
 add("new implication retains exactly bNG/p1nine/sG guards",input.actual.includes("intro hbNG hpNine hsG")&&norm(inv.exact_actual_header_stages[1].after).includes("carry b B = 0 → p 1 = 9 → carry s S = 1 →"),{});
 add("new profile is on existing SAME t-to-s edge",norm(input.actual).includes("fourteen_incoming_nongrowing_seven_profile t s T S ht hs hwTS hts hImmediate.2.1"),{});
 add("both non-immediate alternatives contradict only existing sG",input.actual.includes("have hsNG : carry s S = 0 := hSecond.1")&&input.actual.includes("have hsNG : carry s S = 0 := hThird.1")&&input.branch.includes("carry s S = 1 ∧ s 0 = 14 ∧ R = S+1"),{});
 add("generic conclusion is exactly five requested necessary facts",JSON.stringify(api.generic.conclusion_fields)===JSON.stringify(["carry t T = 0","T = S","t 0 = 7","carry t 1 = 0","carry t (T-1) = 0"]),{});
 add("generic output identity uses positive supplied target width",input.generic.includes("(hjoin 0 hs.1).trans hs0")&&input.foundation.includes("0 < L ∧ 0 < q 0"),{});
 add("overflow contradiction uses accepted output bound and column equation",input.generic.includes("next_column_overflow_outer t T ht.1 htG")&&input.generic.includes("column_equation t 0")&&input.generic.includes("output_bounded t 0")&&input.foundation.includes("nextColumns q L 0 + 10 * carry q 1 = q 0 + 1")&&input.foundation.includes("output q i ≤ 9"),{});
 add("nongrowth helper six fields are used in their exact order",input.helper.includes("r 0 ≤ 18 ∧ carry r 1 ≤ 1 ∧ carry r (L-1) ≤ 1 ∧")&&input.helper.includes("carry r 1 = r 0/10 ∧ 0 = (r 0+carry r (L-1))/10 ∧")&&input.generic.includes("obtain ⟨_, _, hhBound, hlEq, hhEq, he⟩"),{});
 add("both remainders are explicitly reduced before parity arithmetic",input.generic.includes("rw [hout, Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hsum] at he"),{});
 add("width equality comes from existing nextWidth equation",input.generic.includes("simpa only [nextWidth, htNG, if_pos] using hw")&&input.foundation.includes("if carry q L = 0 then L else L + 1"),{});
 const stripped=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("ordinary source has no holes/custom axioms/meta/native-decide",sources.every(s=>!(/\b(sorry|admit|axiom|native_decide|elab|unsafe)\b/).test(stripped(s))),{});
 return {schema:"p196-immediate-fourteen-independent-mechanical-v1",status:"PASS_SOURCE_API_REVIEW_NATIVE_PENDING",check_count:checks.length,checks,creations:creation,full_types:headers,retained_bindings:g,actions:{native:0,controller:0,refs:0,provider_logs:0,payloads:0,census:0}};
}
