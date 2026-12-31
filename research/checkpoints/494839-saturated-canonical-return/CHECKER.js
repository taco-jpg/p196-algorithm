function(I){
const H=(()=>{function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}
;return {textPin,equal};})();
const parse=function(src,module,pin){
 const matches=[...src.matchAll(/^(?:(private|protected|noncomputable)\s+)?(def|theorem|abbrev|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)],rows=[];
 for(let n=0;n<matches.length;n++){
  const m=matches[n],start=m.index,next=n+1<matches.length?matches[n+1].index:src.indexOf("\n#print axioms ",start)>=0?src.indexOf("\n#print axioms ",start)+1:src.lastIndexOf("\nend ")+1;
  let end=next;const before=src.slice(start,next),doc=before.lastIndexOf("\n/--");if(doc>=0){const tail=before.slice(doc);const close=tail.lastIndexOf("-/");if(close>=0&&tail.slice(close+2).trim()==="")end=start+doc+1;}
  const text=src.slice(start,end).trimEnd()+"\n",headerEnd=m[2]==="theorem"?src.indexOf(":= by",start):src.indexOf(":=",start);
  if(headerEnd<0||headerEnd>=end)throw Error("Header separator "+m[3]);
  const header=src.slice(start,headerEnd).trimEnd(),rest=header.slice(m[0].length).trim(),groups=[];let at=0;
  while(at<rest.length&&(rest[at]==="{"||rest[at]==="(")){
   const open=rest[at],begin=at;let stack=[open==="{"?"}":")"];at++;
   while(at<rest.length&&stack.length){const c=rest[at];if(c==="(")stack.push(")");else if(c==="{")stack.push("}");else if(c==="[")stack.push("]");else if(c===stack[stack.length-1])stack.pop();at++;}
   if(stack.length)throw Error("Binder balance "+m[3]);groups.push(rest.slice(begin,at));while(at<rest.length&&/\s/.test(rest[at]))at++;
  }
  if(rest[at]!==":")throw Error("Return colon "+m[3]+" "+rest.slice(at,at+80));
  const ret=rest.slice(at+1).trim(),explicit=groups.map(g=>g[0]==="{"?"("+g.slice(1,-1)+")":g),full_type=explicit.length?"∀ "+explicit.join(" ") + ",\n  "+ret:ret;
  rows.push({name:m[3],qualified_name:module+"."+m[3],kind:m[2],modifier:m[1]||null,source:pin,source_start_utf16:start,source_end_utf16:start+text.length,header,binders:groups,return_type:ret,full_type,complete_declaration:text,header_identity:H.textPin(header),declaration_identity:H.textPin(text)});
 }return rows;
};
const audit=function(I,H,parse){
 const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass}),eq=H.equal,pin=H.textPin;
 const p=JSON.parse(I.parent_api),pc=JSON.parse(I.parent_closure),pa=JSON.parse(I.parent_authority),pi=JSON.parse(I.parent_peer_index);
 const s=I.source,d=I.driver,mod="P196.OriginalArithmeticGuard.SaturatedCanonicalReturn",sp=pin(s),dp=pin(d),rows=parse(s,mod,I.declarations[0].source);
 c("exact source",sp.git_blob==="605f5a0550e698eeb8367b0f5dfa1d92df4f56d4");c("exact driver",dp.git_blob==="8dba69002b7aaeb2eb6fe1e32213c59841e32606");c("10 declarations",rows.length===10);c("complete metadata",eq(rows,I.declarations));
 for(const r of rows){c("whole declaration "+r.name,s.slice(r.source_start_utf16,r.source_end_utf16)===r.complete_declaration);c("header identity "+r.name,eq(pin(r.header),r.header_identity));c("body identity "+r.name,eq(pin(r.complete_declaration),r.declaration_identity));c("complete type driver "+r.name,d.includes("example :\n  "+r.full_type+"\n  := @"+r.qualified_name));c("unique example "+r.name,d.split(":= @"+r.qualified_name+"\n").length===2);}
 const audits=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),da=[...d.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 c("8 ordered audits",audits.length===8&&eq(da,audits.map(x=>mod+"."+x)));c("10 examples",(d.match(/^example :$/gm)||[]).length===10);c("noncomputable driver",d.includes("\nnoncomputable section\n"));
 for(const [label,t]of [["source",s],["driver",d]]){const t0=t.replace(/\/-[\s\S]*?-\//g,"");c("qualified Word "+label,!/(^|[^.A-Za-z0-9_])Word\b/m.test(t0));c("no unchecked placeholder "+label,!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(t0));for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])c("option "+label+" "+opt,t.includes("set_option "+opt));}
 const ms=I.closure.modules,M=new Map(ms.map(x=>[x.module,x])),g=[];
 c("37 modules",ms.length===37&&M.size===37);c("36 inherited whole rows literal",eq(ms.slice(0,-1),pc.modules));c("whole own source",ms.at(-1).source_text===s&&eq(ms.at(-1).source,sp));
 for(const m of ms){c("source identity "+m.module,eq(pin(m.source_text),m.source));const im=[...m.source_text.matchAll(/^import ([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);c("exact imports "+m.module,eq(im,m.imports));for(const dep of im)if(dep!=="Std"){c("present import "+m.module+" -> "+dep,M.has(dep));g.push({consumer:m.module,provider:dep});}}
 c("49 complete graph edges",g.length===49&&eq(g,I.closure.graph));const active=new Set(),done=new Set();let cycle=false;function visit(n){if(active.has(n)){cycle=true;return;}if(done.has(n))return;active.add(n);for(const x of M.get(n).imports)if(M.has(x))visit(x);active.delete(n);done.add(n);}visit(mod);c("acyclic full reachable cone",!cycle&&done.size===37);
 c("32 provider catalogue literal",pa.providers.length===32&&eq(I.authority.qualified_providers,pa.providers));
 for(const r of pa.providers){c("provider source "+r.module,eq(M.get(r.module).source,r.source));c("provider object pin "+r.module,/^[0-9a-f]{40}$/.test(r.object.git_blob)&&/^[0-9a-f]{64}$/.test(r.object.sha256)&&r.object.bytes>0);c("provider status "+r.module,r.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS_PROVIDER");}
 c("3 selected current prerequisites",I.authority.guard13_selected_dependencies.length===3);
 for(const r of I.authority.guard13_selected_dependencies){const old=pa.pending.find(x=>x.module===r.module);c("selected source "+r.module,old&&eq(old.source,r.source)&&eq(M.get(r.module).source,r.source));c("retained historical status "+r.module,r.historical_status===old.status);c("current reported status "+r.module,r.status===(r.module.endsWith("CurrentBadComplement")?"REPORTED_GUARD13_REJECTED_REPAIR_PENDING":"REPORTED_GUARD13_UNINVOKED"));c("receipt qualification pending "+r.module,r.receipt_qualification==="PENDING_ROOT_COMPLETE_ORIGINAL_RECONCILIATION");}
 c("direct parent uncompiled",I.authority.other_source_only_parent.status==="DISTINCT_PEER_CLOSED_SOURCE_ONLY_UNCOMPILED");c("exact peer source",eq(pi.source,I.authority.other_source_only_parent.source));c("exact peer API",eq(pi.api,I.authority.other_source_only_parent.api));c("parent peer closed",pi.status==="CLOSED_UNCHANGED_SOURCE_ONLY");c("own uncompiled",I.authority.own.status==="SOURCE_ONLY_UNCOMPILED_DISTINCT_PEER_PENDING"&&eq(I.authority.own.source,sp)&&eq(I.authority.own.driver,dp));
 c("25 unique complete contracts",I.contracts.length===25&&new Set(I.contracts.map(x=>x.qualified_name)).size===25);
 for(const r of I.contracts){const m=M.get(r.module);c("contract source "+r.qualified_name,!!m&&eq(m.source,r.source));c("contract full declaration "+r.qualified_name,!!m&&m.source_text.includes(r.full_declaration));c("contract full header "+r.qualified_name,!!m&&m.source_text.includes(r.full_header));c("contract header identity "+r.qualified_name,eq(pin(r.full_header),r.header_identity));c("contract declaration identity "+r.qualified_name,eq(pin(r.full_declaration),r.declaration_identity));}
 const R=new Map(rows.map(x=>[x.name,x]));
 c("restart nested let complete",R.get("canonical_restart").return_type.startsWith("let z :=")&&R.get("canonical_restart").return_type.endsWith("P.accepts v"));
 c("return nested let complete",R.get("canonical_return_source").return_type.includes("let z' :=")&&R.get("canonical_return_source").return_type.endsWith("u = stepWord (stepWord z'))"));
 c("accepted path theorem reused",R.get("canonical_forward_chain").complete_declaration.includes("exact forwardChain_accepted P hcP v ws hchain hv"));
 c("exact supplied path required",R.get("canonical_forward_chain").header.includes("(hchain : checkForwardChain v ws = true)"));
 c("later shape required",R.get("canonical_return_source").header.includes("(hshape : OddNearFull18At u r)"));
 c("same C later source",R.get("canonical_return_source").complete_declaration.includes("H2_odd_entry_provenance C hcC hsC"));
 c("same C later saturation",R.get("canonical_return_source").complete_declaration.includes("saturated_canonical_history C hsat u r w' nextEntry hG'"));
 c("exact H2 injection",R.get("source_second_image_accepted").complete_declaration.includes("Or.inr (Or.inr ⟨w, hr, ha, hg, rfl⟩)"));
 c("coverage exact exceptions",R.get("TwoStepSourceCoverage").complete_declaration.includes("v ≠ seedWord → v ≠ stepWord seedWord →"));
 c("coverage equivalence",R.get("accepted_languages_equal_iff_coverage").return_type.includes("↔\n      TwoStepSourceCoverage C"));
 c("separating witness conditional",R.get("uncovered_word_separates").header.includes("(huncovered : ¬ ∃ w"));
 c("original supplier retained",R.get("original_self_saturated_returns").complete_declaration.includes("original_self_saturated_two_step M hc hs hseed"));
 c("coverage remains equivalence at endpoint",R.get("original_self_saturated_returns").return_type.endsWith("TwoStepSourceCoverage C)"));
 c("no machine equality premise",!s.includes("(P = C)")&&!s.includes("(C = P)"));
 c("no new finite enumeration",!/\b(decide|omega|interval_cases|fin_cases)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
 return {schema:"P196_SATURATED_CANONICAL_RETURN_AUTHOR_STATIC_CHECKS_V1",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,open_findings:checks.filter(x=>!x.pass).length,checks,execution:{lean:false,source:false,provider:false,certificate:false,original_endpoint:false},qualification:"Text/hash/contract comparisons only; no Lean elaboration or kernel result."};
};
return audit(I,H,parse);
}
