(function(input){

function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function stableJSON(v) {
  if(Array.isArray(v)) return "["+v.map(stableJSON).join(",")+"]";
  if(v&&typeof v==="object") return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stableJSON(v[k])).join(",")+"}";
  return JSON.stringify(v);
}
function identical(a,b){return stableJSON(a)===stableJSON(b);}
function pyJSONGlobals(source){
  const matches=[...source.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)], out={};
  for(let i=0;i<matches.length;i++){
    const m=matches[i],end=i+1<matches.length?matches[i+1].index:source.length;
    try{out[m[1]]=JSON.parse(source.slice(m.index+m[0].length,end).trim());}catch(_){}
  }
  return out;
}
function topDef(source,name){
  const start=source.indexOf("def "+name+"(");
  if(start<0)throw Error("Missing function "+name);
  const ends=[source.indexOf("\ndef ",start+1),source.indexOf('\nif __name__ == "__main__":',start+1)].filter(x=>x>=0);
  return source.slice(start,ends.length?Math.min(...ends):source.length).trimEnd();
}
function pythonDelimiterSanity(source){
  const stack=[];let i=0,strings=0;
  while(i<source.length){
    const ch=source[i];
    if(ch==="#"){const n=source.indexOf("\n",i);i=n<0?source.length:n+1;continue;}
    if(ch==='"'||ch==="'"){
      const triple=source.slice(i,i+3)===ch.repeat(3),quote=ch.repeat(triple?3:1);
      i+=quote.length;let closed=false;
      while(i<source.length){
        if(source[i]==="\\"){i+=2;continue;}
        if(source.slice(i,i+quote.length)===quote){i+=quote.length;closed=true;strings++;break;}
        i++;
      }
      if(!closed)throw Error("Unclosed Python string");
      continue;
    }
    if("([{".includes(ch))stack.push(ch);
    else if(")]}".includes(ch)){
      const expected={")":"(","]":"[","}":"{"}[ch];
      if(stack.pop()!==expected)throw Error("Mismatched Python delimiter at "+i);
    }
    i++;
  }
  if(stack.length)throw Error("Unclosed Python delimiter");
  if(/^\t/m.test(source))throw Error("Tab indentation");
  return {strings,balanced_delimiters:true,python_ast_executed:false};
}
function verifyJournal(j){
 const records=[];
 for(const f of j.files){
  if(gitBlob(f.before)!==f.baseline_git_blob||gitBlob(f.after)!==f.selected_git_blob)throw Error("Journal endpoints "+f.filename);
  let s=f.before;
  for(const stage of f.stages){
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Forward initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    if(s.slice(p.offset,p.offset+p.before.length)!==p.before)throw Error("Forward position "+stage.name);
    s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);
   }
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Forward terminal "+stage.name);
  }
  if(s!==f.after)throw Error("Whole forward "+f.filename);
  for(const stage of [...f.stages].reverse()){
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Inverse initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    const at=p.offset+stage.spans.filter(q=>q.offset<p.offset).reduce((n,q)=>n+q.after.length-q.before.length,0);
    if(s.slice(at,at+p.after.length)!==p.after)throw Error("Inverse position "+stage.name);
    s=s.slice(0,at)+p.before+s.slice(at+p.after.length);
   }
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Inverse terminal "+stage.name);
  }
  if(s!==f.before)throw Error("Whole inverse "+f.filename);
  records.push({file:f.filename,stages:f.stages.length,positions:f.stages.reduce((n,x)=>n+x.spans.length,0),forward_exact:true,inverse_exact:true});
 }
 return records;
}
function pyExports(wrapper,targets){
 const out=new Set(["__file__","__name__",...[...wrapper.matchAll(/^(?:def )?([A-Za-z_]\w*)\s*(?:=|\()/gm)].map(m=>m[1])]);
 for(const match of wrapper.matchAll(/for _name in \(([\s\S]*?)\):/g)){
  for(const m of match[1].matchAll(/"([A-Za-z_]\w*)"/g))out.add(m[1]);
 }
 for(const name of Object.keys(targets))out.add(name);
 return out;
}
function refs(source,prefix){return [...new Set([...source.matchAll(new RegExp("\\b"+prefix+"\\.([A-Za-z_]\\w*)","g"))].map(m=>m[1]))].sort();}


function verify(x){
 const checks=[];function ck(name,ok,evidence={}){checks.push({id:checks.length+1,name,pass:!!ok,evidence});if(!ok)throw Error(name);}
 const s=x.source,a=x.api,e=a.endpoints[0],h=e.full_public_type;
 ck("Exact full source identity",gitBlob(s)==="953e2a9c29e662ca596912aa62629669be44cda3"&&utf8(s).length===6805);
 ck("Exact accepted Foundation identity",gitBlob(x.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("Accepted reference source identity",gitBlob(x.reference)==="f04e9e2f4765d95b7999527cb6730768a964c6d7");
 ck("Sole actual Foundation import",identical([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("One complete ordinary public theorem",s.match(/^theorem /gm)?.length===1&&!/^(?:private theorem|def|abbrev|structure|axiom|opaque|elab)\b/m.test(s));
 ck("Full source header equals API type",s.includes(h+" := by")&&s.indexOf(h)===s.indexOf("theorem "));
 ck("Eight explicit inputs with no hidden premise",identical([...h.matchAll(/\((\w+)\s*:/g)].map(m=>m[1]),["q","L","hq","hW","h0","h1","h2","h3"])&&e.explicit_argument_count===8);
 ck("Actual target width and exact four outputs remain hypotheses",["(hq : Admissible L q)","(hW : 4 ≤ nextWidth q L)","(h0 : nextColumns q L 0 = 10)","(h1 : nextColumns q L 1 = 4)","(h2 : nextColumns q L 2 = 18)","(h3 : nextColumns q L 3 = 9)"].every(t=>h.includes(t)));
 const expected=["4 ≤ L","9 ≤ L","carry q L = 0","q 0 = 5","q 1 = 2","q 2 = 9","q 3 = 4","carry q 1 = 0","carry q 2 = 0","carry q 3 = 0","carry q 4 = 0","carry q (L - 1) = 0","carry q (L - 2) = 0","carry q (L - 3) = 0","carry q (L - 4) = 1"];
 const result=h.slice(h.lastIndexOf(") :")+3).split("∧").map(t=>t.trim());
 ck("All15 required output fields exact",identical(result,expected)&&identical(e.output_conjuncts.map(f=>f.type),expected));
 const tuple=s.match(/  exact ⟨([\s\S]*?)⟩\n\n#print/)[1].split(",").map(t=>t.trim());
 ck("All15 actual constructor bindings align",identical(tuple,e.output_conjuncts.map(f=>f.binding)));
 ck("No vacuous support-definition field",Object.keys(a.full_support_definitions).length===0&&a.private_support_declarations.length===0);
 ck("All accepted public API declarations occur literally in Foundation",Object.values(a.accepted_api_signatures).length===9&&Object.values(a.accepted_api_signatures).every(t=>t.length>40&&x.foundation.includes(t)));
 ck("No imported-private API or elaboration adapter",!/\b(?:growing_outer_ten|mkPrivateNameCore|mkConst|accepted754|centralOne|unsafe|native_decide|sorry|admit|axiom)\b/.test(s.replace(/#print axioms/g,""))&&!/^import Lean$/m.test(s));
 ck("No unsupported by_contra syntax",!/\bby_contra\b/.test(s));
 const options=t=>[...t.matchAll(/^set_option .+$/gm)].map(m=>m[0]);
 ck("Options are unchanged accepted Foundation-only reference options",identical(options(s),options(x.reference)));
 ck("Growth and nongrowth derive from actual bounded terminal carry",["have cb := carry_bounded q L hq.2.2.1","have hClockBound := cb L (Nat.le_refl L)","have hClock : carry q L = 0 ∨ carry q L = 1 := by omega"].every(t=>s.includes(t)));
 const g=s.slice(s.indexOf("  have hNG :"),s.indexOf("  have hL : 4 ≤ L"));
 ck("Growing L=3 is retained",g.includes("have hWV : 4 ≤ L + 1")&&g.includes("have hi2 : 2 < L := by omega")&&!/3 < L|4 ≤ L|folded_emission_overflow q L 3/.test(g.replace("4 ≤ L + 1","")));
 ck("Growth uses exact outer equation and reflected transition",["next_column_overflow_outer q L hq.1 hG","hq0 : q 0 = 9","hl1 : carry q 1 = 0","hh1eq : carry q (L - 1) = 1"].every(t=>g.includes(t)));
 ck("Growth second output carries exact14/low1 information",["he1 : q 1 % 10 = 4","hq1 : q 1 = 14","hl2 : carry q 2 = 1","change (q 1 + carry q 1) / 10 = 1"].every(t=>g.includes(t)));
 ck("Growth third18 contradiction uses actual delayed reflection",g.includes("(q 2 + 1) % 10 + (14 + carry q (L - 2)) % 10 = 18")&&g.includes("have hh2 := cb (L - 2) (Nat.sub_le _ _)")&&g.includes("folded_delay_update q L 1 hi1 hq.2.2.2.1"));
 const n=s.slice(s.indexOf("  have hL : 4 ≤ L"));
 ck("NG source width derives from original target width",n.includes("simpa [nextWidth, hNG] using hW")&&n.indexOf("have hL :")<n.indexOf("have hi3 : 3 < L"));
 ck("Four NG emission equations use exact SAME row",["folded_emission_no_overflow q L 0 hq.1 hq.2.2.2.1 hNG","folded_emission_no_overflow q L 1 hi1 hq.2.2.2.1 hNG","folded_emission_no_overflow q L 2 hi2 hq.2.2.2.1 hNG","folded_emission_no_overflow q L 3 hi3 hq.2.2.2.1 hNG"].every(t=>n.includes(t)));
 ck("Known low cuts normalize every NG emission",["[Nat.sub_zero, hl0, Nat.add_zero]","[ix1, hl1, Nat.add_zero]","[ix2, hl2, Nat.add_zero]","[ix3, hl3, Nat.add_zero]"].every(t=>n.includes(t)));
 ck("All fixed reflected indices are normalized explicitly",[1,2,3].every(i=>n.includes("have ix"+i+" : L - 1 - "+i+" = L - "+(i+1)+" := by omega")));
 ck("All low1..4 are proved from actual carry recurrences",[1,2,3,4].every(i=>n.includes("change (q "+(i-1)+" + carry q "+(i-1)+") / 10 = 0")));
 ck("All reflected cut bounds come from accepted carry_bounded",[1,2,3,4].every(i=>n.includes("have hh"+i+" := cb (L - "+i+") (Nat.sub_le _ _)")));
 ck("Width9 uses exactly the five low-cut identifications",[0,1,2,3,4].every(i=>n.includes("simpa only [hi] using hl"+i))&&n.includes("L - 4 = 0 ∨ L - 4 = 1 ∨ L - 4 = 2")&&n.includes("L - 4 = 3 ∨ L - 4 = 4")&&n.includes("hh4eq : carry q (L - 4) = 1"));
 const eh=h.replace(/^theorem \w+/,"example");
 ck("Imported audit contains exact full8 type and literal eight-argument call",x.audit.includes(eh+" := by")&&x.audit.includes("exact ten_four_eighteen_nine_incoming_profile q L hq hW h0 h1 h2 h3"));
 ck("Imported audit includes unspecialized endpoint check",x.audit.includes("#check @"+e.name)&&x.audit.match(/^example\b/gm)?.length===1);
 ck("Exactly one full source axiom audit",identical([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),["ten_four_eighteen_nine_incoming_profile"]));
 ck("Separate full-type artifact matches literal API header",x.types.types[e.name]===h&&x.types.source_git_blob===a.source_git_blob);
 const inv=verifyJournal(x.inverse);
 ck("All four complete source/API/type/audit creation inverses exact",inv.length===4&&inv.every(r=>r.stages===1&&r.positions===1));
 const cells=x.notes.proof.nongrowth_exact_cells;
 ck("Four stated cell identities check directly without enumerating candidates",cells.length===4&&cells.every(r=>2*r.q+r.reflected_out===r.output&&r.q+r.reflected_out<10&&Math.floor((r.q+r.low_in)/10)===r.low_out&&Math.floor((r.q+r.reflected_out)/10)===r.reflected_in&&r.reflected_out===r.output%2));
 ck("No computational enumeration or new census requested by metadata",a.enumeration_queries===0&&a.compiler_invocations===0&&a.status==="SOURCE_ONLY_NATIVE_PENDING");
 return{schema:"p196-ten-four-eighteen-nine-profile-author-checks-v1",status:"PASS",check_count:checks.length,checks,constructor_bindings:e.output_conjuncts,creation_inverse:inv,explicit_arithmetic_records:cells,execution:{javascript_source_checks:true,candidate_enumerations:0,graph_searches:0,lean_execution:0,provider_requests:0,ref_changes:0},qualification:"Source/API correspondence and direct stated arithmetic only. Independent mathematical peer and first native verification remain separate."};
}
return verify(input);

})
