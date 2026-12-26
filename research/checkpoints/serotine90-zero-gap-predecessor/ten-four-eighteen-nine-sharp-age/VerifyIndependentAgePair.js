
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



function verifyIndependentAgePackets(input) {
const checks=[];const ck=(name,pass)=>{if(!pass)throw Error(name);checks.push({name,pass:true});};
const norm=s=>s.replace(/\s+/g," ").trim();
const all=[["age12",input.age],["sharp24",input.sharp]];
for(const [label,data]of all){
 const f=data.files;
 for(const [name,row]of Object.entries(f))ck(label+" complete literal "+name,gitBlob(row.content)===row.git_blob&&utf8(row.content).length===row.utf8_bytes);
 const src=f.source.content,api=JSON.parse(f.api.content),inv=JSON.parse(f.inverse.content);
 ck(label+" explicit proof options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
 ck(label+" no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(src));
 ck(label+" complete four-file creation inverse",inv.files.length===4&&inv.files.every(r=>r.before===""&&gitBlob(r.before)===r.before_git_blob&&gitBlob(r.after)===r.after_git_blob&&r.positions.length===1&&r.positions[0]===0&&Object.values(f).some(x=>x.content===r.after)));
 for(const e of api.endpoints){
  const inputs="(k : Nat) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L) (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 4) (h2 : columnSum d L 2 = 18) (h3 : columnSum d L 3 = 9)";
  ck(label+" full9 exact original inputs "+e.short_name,e.explicit_argument_count===9&&JSON.stringify(e.argument_order)===JSON.stringify(["k","d","L","hd","hL","h0","h1","h2","h3"])&&norm(e.full_public_type).startsWith("theorem "+e.short_name+" "+inputs+" : "));
  ck(label+" literal theorem header "+e.short_name,src.includes(e.full_public_type+" := by"));
  ck(label+" complete unspecialized imported call "+e.short_name,norm(f.audit.content).includes(e.short_name+" k d L hd hL h0 h1 h2 h3"));
 }
 ck(label+" declared endpoint count",(src.match(/^theorem /gm)||[]).length===api.endpoints.length&&(f.audit.content.match(/^example\b/gm)||[]).length===api.endpoints.length);
}
const a=input.age.files,s=input.sharp.files,as=norm(a.source.content),ss=norm(s.source.content);
ck("Exact bounded age source identity",a.source.git_blob==="38f7b94bf0b5fd51745a23b6e6867b97739d5eaa");
ck("Exact sharp age source identity",s.source.git_blob==="2e4744cf58a40a843fe488234b87561c798fc6d1");
ck("Same accepted Foundation bytes",a.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&s.foundation.content===a.foundation.content);
ck("Accepted numeric width endpoint has both bounds",norm(a.foundation.content).includes("theorem numeric196_width_bounds (K : Nat) : ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
ck("Accepted canonical uniqueness identifies decimal length",norm(a.foundation.content).includes("theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) : decimalLength n = L"));
ck("Width transport uses same n and both canonical proofs",as.includes("(orbit 196 k) e W he).symm.trans (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d L hd)")&&as.includes("simpa only [hWL] using hUpper"));
ck("Positive age derived before calling one-step supplier",as.indexOf("have hk : 1 ≤ k := by omega")<as.indexOf("obtain ⟨a, V, v, ha"));
ck("Actual incoming supplier exact held source",a.incoming.git_blob==="bc23388c86253756654f3a700f5020d77d2904ce"&&norm(a.incoming.content).includes("Canonical (orbit 196 (k - 1)) a V ∧")&&norm(a.incoming.content).includes("4 ≤ V ∧ 9 ≤ V ∧ 9 ≤ L"));
ck("All actual incoming arguments supplied in order",as.includes("actual196_ten_four_eighteen_nine_incoming_profile k d L hk hd hL h0 h1 h2 h3"));
ck("The same predecessor ha supplies the second width bound",as.includes("actual196_canonical_width_upper (k - 1) a V ha"));
ck("Full old FourIncoming public endpoint retained",a.fourIncoming.git_blob==="9def1a1d05539485c0b9be0ab77c56e2e12e5493"&&as.includes("CanonicalFourIncoming (orbit 196 (k - 4)) d L := by")&&as.includes("exact actual196_ten_four_eighteen_nine_return k d L (by omega) hd hL h0 h1 h2 h3"));

ck("Sharp source imports exact same bounded age",s.age.content===a.source.content);
ck("Exact numeric sixth and sharp suppliers",s.parent.git_blob==="3238daa08737b1c5864da2f43373bc4558fb05f8"&&s.sharp.git_blob==="147fda84242f9422447411a504e202dc5803a95a");
ck("Full Sixth canonical definition keeps original four times",norm(s.parent.content).includes("∃ a A b B c C v V, Canonical (orbit n 3) a A ∧ Canonical (orbit n 2) b B ∧ Canonical (orbit n 1) c C ∧ Canonical n v V"));
ck("Canonical supplier is called once", (s.source.content.match(/have hOld := actual196_ten_four_eighteen_nine_sixth_column_return/g)||[]).length===1);
ck("Old result saved before witness decomposition",ss.indexOf("have hRetained := hOld")<ss.indexOf("obtain ⟨a, A, b, B, c, C, v, V"));
ck("Complete same eight witnesses and16 facts destructured",ss.includes("obtain ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv, haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba, hCB, hcb, hVC, hvc, hSixth⟩ := hOld"));
ck("Sharp theorem receives same rows and all joins",ss.includes("four_incoming_ten_four_eighteen_nine_sharp_widths (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A) V C B A hvAdm hcAdm hbAdm haAdm hVC hCB hBA hvc hcb hba"));
for(let i=0;i<4;i++)ck("Target profile equation transported through full join "+i,ss.includes("((hda "+i+" (by omega)).symm.trans h"+i+")"));
ck("Sharp original full result and width bounds destructured in order",ss.includes("obtain ⟨hRawSixth, hC14, hV13, hCV, hBC, hAC, hTargetEq, hTarget14⟩ := hSharp"));
ck("No subtracted-time underflow assumption",ss.includes("have hk12 := actual196_ten_four_eighteen_nine_age_at_least_twelve k d L hd hL h0 h1 h2 h3")&&ss.includes("have hIndex : k - 4 + 1 = k - 3 := by omega"));
ck("Correct public orbit_add and SAME c time",ss.includes("(LychrelCertificates.orbit_add 196 (k - 4) 1).symm")&&ss.includes("have hcActual : Canonical (orbit 196 (k - 3)) c C := by rw [← hTime] exact hc"));
ck("Accepted width bound applied at k-3",ss.includes("DecimalWidthGrowth.numeric196_width_bounds (k - 3)")&&ss.includes("(orbit 196 (k - 3)) e W he).symm.trans (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 (k - 3)) c C hcActual)"));
ck("Correct time-specific upper width",ss.includes("have hCUpper : 2 * C ≤ (k - 3) + 7 := by simpa only [hWC] using hUpper"));
ck("Original target width equality, not a new representative",ss.includes("have hL14 : 14 ≤ L := by simpa only [hAL] using hTarget14"));
ck("Entire prior proof is first returned component",ss.includes("exact ⟨hRetained, hk24, hL14⟩"));
const sum=(x,y,m)=>x.map((n,i)=>n+m*y[i]);
ck("Exact affine certificate positive age",JSON.stringify(sum([1,-2,0,0,7],[0,1,0,0,-4],2))===JSON.stringify([1,0,0,0,-1]));
ck("Exact affine certificate age12",JSON.stringify(sum([1,0,-2,0,6],[0,0,1,0,-9],2))===JSON.stringify([1,0,0,0,-12]));
ck("Exact affine certificate age24",JSON.stringify(sum([1,0,0,-2,4],[0,0,0,1,-14],2))===JSON.stringify([1,0,0,0,-24]));
ck("Age12 supplies all4 and3 subtractions",12>=4&&12>=3&&12>=1);
const r12=new Function(input.author12+";return verifyActual104189Age;")()(input.age);
const r24=new Function(input.author24+";return verifySharpAge104189;")()(input.sharp);
ck("Exact author32 reproduction",JSON.stringify(r12)===JSON.stringify(input.author12Expected)&&r12.checks.length===32);
ck("Exact author42 reproduction",JSON.stringify(r24)===JSON.stringify(input.author24Expected)&&r24.checks.length===42);
return {schema:"p196-root179-independent-age12-and-sharp24-review-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,passed:checks.length,counts:{sources:2,endpoints:3,full_explicit_arguments:27,creation_inverses:8,author_checks_reproduced:74},algebra:"Nonnegative affine certificates over k,L,V,C; natural subtractions justified by derived k>=12. No finite orbit census.",scope:"Necessary conditions for the caller-supplied actual196 prefix, preserving complete existing canonical results; no occurrence or P196 conclusion.",actions:{native:0,provider:0,archive:0,ref:0,census:0}};
}
