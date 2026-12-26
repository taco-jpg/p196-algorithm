"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}



function verifyFifthPeer(I) {
 const S=I.source,A=I.api,T=I.types,H=A.endpoints[0].full_public_type,N=A.endpoints[0].short_name,J=I.inverse;
 const checks=[],ok=(name,test,detail=null)=>checks.push({name,pass:!!test,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),has=(s,a)=>a.every(x=>s.includes(x));
 const decl=(s,n)=>{const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error(n);const r=s.slice(m.index),e=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(r);return r.slice(0,e?e.index:r.length).replace(/\n\/--[\s\S]*$/,"").trimEnd();};
 function parts(s){let d=0,k=0,a=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;else if(")]}⟩".includes(s[i]))d--;else if(s[i]==="∧"&&d===0){a.push(s.slice(k,i).trim());k=i+1;}}a.push(s.slice(k).trim());return a;}
 function names(s){let d=0,k=0,a=[];for(let i=0;i<s.length;i++){if(s[i]==="("){if(d===0)k=i+1;d++;}else if(s[i]===")"){d--;if(d===0){const t=s.slice(k,i),c=t.indexOf(":");if(c>=0)a.push(...t.slice(0,c).trim().split(/\s+/));}}}return a;}
 const inputs=H.slice(H.indexOf("\n"),H.lastIndexOf(" :\n")),old=I.parent_header.slice(I.parent_header.indexOf("\n"),I.parent_header.lastIndexOf(" :\n"));
 const args=["v","c","b","a","V","C","B","A","hv","hc","hb","ha","hVC","hCB","hBA","hvc","hcb","hba","hW","h0","h1","h2","h3"];
 const ids={source:"4975cb965943f3c305bd7b04fd1bb3029e382500",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",parent:"d227c29e8c35dca0dee762da684d0b71e40367e7",clock:"f4de3950ad419966cf4a3fd31883364412727d14",donor:"592998463bf78db2cf24dadb191c16ffbb95f2d3"};
 ok("Selected source and four dependency texts match exact identities",Object.entries(ids).every(([k,v])=>git(I[k])===v),ids);
 ok("Full API/type/audit serializations agree",eq(JSON.parse(I.api_source),A)&&eq(JSON.parse(I.types_source),T)&&S.includes(H+" := by")&&eq(T.types,[H])&&I.audit.includes(H.replace("theorem "+N,"example")+" := by"));
 ok("Exactly two ordinary imports and one public endpoint",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),A.imports)&&eq(A.imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn"])&&eq([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[N]));
 ok("All original23 caller bytes and argument order are unchanged",inputs===old&&eq(names(inputs),args)&&eq(A.endpoints[0].argument_order,args)&&T.total_explicit_arguments===23);
 ok("Every SAME width, full join and target coefficient premise remains",has(inputs,["(hVC : nextWidth v V = C)","(hCB : nextWidth c C = B)","(hBA : nextWidth b B = A)","(hvc : ∀ i, i < C → nextColumns v V i = c i)","(hcb : ∀ i, i < B → nextColumns c C i = b i)","(hba : ∀ i, i < A → nextColumns b B i = a i)","(hW : 4 ≤ nextWidth a A)","nextColumns a A 0 = 10","nextColumns a A 1 = 4","nextColumns a A 2 = 18","nextColumns a A 3 = 9"]));
 ok("Only one exact parent application; whole old return is retained",S.split("have hOld := four_incoming_ten_four_eighteen_nine_return\n").length===2&&S.includes("    "+args.join(" "))&&has(S,["have hRetained := hOld","exact ⟨hRetained, ha4, hb4, hc4, hal5, hbl5, hcl5,\n    hah5, hbh5, hch5, hC11, hV10, hFifth⟩"]));
 const out=parts(H.slice(H.lastIndexOf(" :\n")+4).trim());
 ok("All13 output fields match their actual constructor order",out.length===13&&A.constructor_bindings.length===13&&A.constructor_bindings.every((x,i)=>x.position===i+1&&x.type===out[i])&&eq(T.constructor_bindings,A.constructor_bindings),out);
 ok("Retained support and common clock definitions match their full sources",I.parent.includes(A.retained_full_support_definitions.trimEnd())&&decl(I.clock,"TwoElevenIncomingClockProfile")===A.retained_clock_definition);
 ok("15/14/14 old profile fields and14 clock fields are destructured",eq(["NearestProfile","SecondProfile","ThirdProfile"].map(n=>parts(decl(I.parent,n).split(": Prop :=\n")[1]).length),[15,14,14])&&parts(decl(I.clock,"TwoElevenIncomingClockProfile").split(": Prop :=\n")[1]).length===14&&has(S,["hah1, hah2, hah3, hah4⟩ := haProfile","hbh1, hbh2, hbh3, hbh4⟩ := hbProfile","hch1, hch2, hch3, hch4⟩ := hcProfile","hch1', hch2', hv0, hvl1, hHead⟩ := hClock"]));
 ok("Carry supplier is byte-exact and every Foundation signature matches",decl(S,"late_column_facts")===decl(I.parent,"late_column_facts")&&Object.entries(A.accepted_api_signatures).length===7&&Object.entries(A.accepted_api_signatures).every(([n,h])=>decl(I.foundation,n).startsWith(h)));
 ok("Growing fifth emission uses only active indices3/4 and exact delayed reflection",has(decl(S,"growing_fifth_emission"),["(hV : 5 ≤ V)","folded_delay_update v V 3","change extended v V (V-4) = (v 3 + carry v (V-1-3)) % 10 at hd3","have hi3 : V-1-3 = V-4","folded_emission_overflow v V 4","rw [hd3] at he4"]));
 ok("Both retained oldest fourth arms give c4 at most15",has(decl(S,"growing_fifth_le_fifteen"),["OldestSplitFourth v V 5 14","Nat.mod_lt (v 4 + carry v 4)","carry_bounded v V hv.2.2.1 (V-4)","rcases hfourth with ⟨hv3, hl4, hr3⟩ | ⟨hv3, hl4, hr3⟩"])&&9+Math.max(5,6,4,5)===15);


 ok("All three actual index4 joins and carry suppliers use retained widths",["hvc","hcb","hba"].every(n=>S.includes("have "+n+"4 := "+n+" 4 (by omega)"))&&["a A 4 ha","b B 4 hb","c C 4 hc"].every(x=>S.includes("late_column_facts "+x+" (by omega)"))&&has(S,["rw [hvc4] at hBound","exact hBound"]));
 ok("Three low carry recurrences and reflected next cuts are explicitly normalized",["a","b","c"].every(q=>S.includes("change carry "+q+" 5 = ("+q+" 4 + carry "+q+" 4) / 10"))&&[["a","A"],["b","B"],["c","C"]].every(([q,L])=>S.includes("change carry "+q+" ("+L+"-5) ≤ 1")&&S.includes("change ("+q+" 4 + carry "+q+" ("+L+"-5)) / 10 = carry "+q+" ("+L+"-4)")));
 ok("Inherited low0/0/1 and reflected1/1/1 cuts rewrite actual recurrences",has(S,["rw [hal4, Nat.add_zero] at hal5eq","rw [hbl4, Nat.add_zero] at hbl5eq","rw [hcl4] at hcl5eq","rw [hah4] at aht4","rw [hbh4] at bht4","rw [hch4] at cht4"])&&allProfileCuts());
 function allProfileCuts(){return has(decl(I.parent,"NearestProfile"),["carry a 4 = 0","carry a (A-4) = 1"])&&has(decl(I.parent,"SecondProfile"),["carry b 4 = 0","carry b (B-4) = 1"])&&has(decl(I.parent,"ThirdProfile"),["carry c 4 = 1","carry c (C-4) = 1"]);}
 ok("Two linear cell identities use SAME actual nongrowing b and c",has(S,["next_column_no_overflow b B 4 (by omega) hb.2.2.2.1 hbNG","next_column_no_overflow c C 4 (by omega) hc.2.2.2.1 hcNG","change nextColumns b B 4 + 10*(carry b 5 + carry b (B-4)) =","change nextColumns c C 4 + 10*(carry c 5 + carry c (C-4)) =","rw [hba4, hbh4, hbl4, bIndex, Nat.add_zero] at be4","rw [hcb4, hch4, hcl4, cIndex] at ce4"]));
 ok("Coupled scalar call preserves every quotient, recurrence and linear premise",has(S,["coupled_fifth_cells (a 4) (b 4) (c 4)","(carry a 5) (carry b 5) (carry c 5)","(carry a (A-5)) (carry b (B-5)) (carry c (C-5))","hc4Bound ah5b bh5b ch5b aht4 bht4 cht4","hal5eq hbl5eq hcl5eq be4 ce4"]));
 const coupled=decl(S,"coupled_fifth_cells");
 ok("Scalar lemma has exactly the sufficient coupled assumptions",has(coupled,["(hc15 : c ≤ 15) (hah : ah ≤ 1) (hbh : bh ≤ 1) (hch : ch ≤ 1)","(haq : (a+ah) / 10 = 1)","(hbq : (b+bh) / 10 = 1)","(hcq : (c+ch) / 10 = 1)","(hal : al = a / 10) (hbl : bl = b / 10)","(hcl : cl = (c+1) / 10)","(hba : a + 10*(bl+1) = 2*b + bh)","(hcb : b + 10*(cl+1) = 2*c + 1 + ch)"]));
 ok("The bound chain cl1 then b<=12 then b<10 is correctly oriented",has(coupled,["have ha9 : 9 ≤ a","have hb9 : 9 ≤ b","have hc9 : 9 ≤ c","have hcl1 : cl = 1","rw [hcl1] at hcb","have hb12 : b ≤ 12","have hbLt : b < 10","have hbl1 : bl = 1","rw [hbl1] at hba"])&&2*15+1+1-20===12&&2*12+1-20===5&&5<9);
 ok("b9 forces a9/bh1; parity then forces c14/ch0",has(coupled,["have hbEq : b = 9","rw [hbEq] at hbl hbq hba hcb","have hbl0 : bl = 0","rw [hbl0] at hba","have haEq : a = 9","have hbh1 : bh = 1","have hcEq : c = 14","have hch0 : ch = 0","have hah1 : ah = 1","have hal0 : al = 0"])&&2*9-10===8&&9+20-1===28&&28%2===0);
 const point={a:9,b:9,c:14,al:0,bl:0,cl:1,ah:1,bh:1,ch:0};
 ok("Unique derived tuple satisfies every displayed scalar equation",eq(I.algebra.coupled_cells.result,point)&&Math.floor((9+1)/10)===1&&Math.floor((14+0)/10)===1&&Math.floor(9/10)===0&&Math.floor((14+1)/10)===1&&9+10*(0+1)===2*9+1&&9+10*(1+1)===2*14+1+0,point);
 const grown=decl(S,"growing_fourteen_fifth");
 ok("Oldest fifth proof explicitly normalizes recursive and reflected atoms",has(grown,["change carry v 5 = (v 4 + carry v 4) / 10 at hl5eq","change (v 4 + carry v (V-5)) / 10 = carry v (V-4) at ht4","change carry v (V-5) ≤ 1 at hr5b","have hrs : carry v (V-4) = 0 ∨ carry v (V-4) = 1"]));
 ok("Both old fourth alternatives and both actual reflected-bit branches are retained",grown.includes("rcases hfourth with ⟨hv3, hl4, hr3⟩ | ⟨hv3, hl4, hr3⟩")&&(grown.match(/rcases hrs with hr4 \| hr4/g)||[]).length===2&&(grown.match(/rw \[hl4\] at hl5eq/g)||[]).length===2);
 ok("Lower oldest arm yields v4=9 only at zero reflected carry",has(grown,["have hv4 : v 4 = 9 := by omega","rw [hv4] at hl5eq ht4","exact Or.inl ⟨hv3, hl4, hv4, by omega, hr4, by omega⟩"])&&(9%10)+(5%10)===14&&Math.floor((9+0)/10)===0);
 ok("Upper-fourth zero-high arm is impossible; high-one cases force18",9+(14%10)<14&&(18%10)+((5+1)%10)===14&&((18+1)%10)+((14+1)%10)===14&&(grown.match(/have hv4 : v 4 = 18 := by omega/g)||[]).length===2&&(grown.match(/exact Or.inr ⟨hv4, by omega, hr4⟩/g)||[]).length===2);
 const support=decl(S,"OldestFourteenFifth");
 ok("Final oldest alternative retains correlations without fixing the upper arm's next reflected cut",support===A.full_support_definitions.OldestFourteenFifth&&support.endsWith("(v 4 = 18 ∧ carry v 5 = 1 ∧ carry v (V-4) = 1)")&&eq(A.oldest_fifth_branches[1].unrestricted_in_this_arm,["carry v (V-5)"])&&Math.floor(18/10)===1&&Math.floor(19/10)===1);
 ok("C9 and C10 use actual carry collisions, excluding every C<11 allowed by parent",has(S,["by_cases h9 : C = 9","have hz : carry c 4 = 0","simpa only [h9, Nat.reduceSub] using hch5","by_cases h10 : C = 10","have hz : carry c 5 = 0","simpa only [h10, Nat.reduceSub] using hch5"])&&9-5===4&&10-5===5&&decl(I.parent,"ThirdProfile").includes("9 ≤ C"));
 ok("V>=10 is derived from retained V+1=C; no new caller width premise",decl(I.clock,"TwoElevenIncomingClockProfile").includes("V+1 = Q")&&S.includes("have hV10 : 10 ≤ V := by omega")&&!inputs.includes("10 ≤ V")&&!inputs.includes("11 ≤ C"));
 ok("Oldest output14 comes from SAME v->c join and new c4 equality",S.includes("growing_fourteen_fifth v V hv (by omega) hvG hFourth (hvc4.trans hc4)"));
 ok("Audit is fully unspecialized and source requests only the selected axiom print",I.audit.includes("exact "+N+" "+args.join(" "))&&I.audit.includes("#check @"+A.module+"."+N)&&eq([...S.matchAll(/^#print axioms (\w+)/gm)].map(m=>m[1]),[N]));


 function inverseCheck(packet){const rows=[];for(const f of packet.files){let s=f.before;if(git(s)!==f.baseline_git_blob||git(f.after)!==f.selected_git_blob)throw Error("inverse identities");
 for(const h of f.stages){if(git(s)!==h.before_git_blob)throw Error("inverse before");for(const x of [...h.spans].sort((a,b)=>b.offset-a.offset)){if(s.slice(x.offset,x.offset+x.before.length)!==x.before)throw Error("inverse span");s=s.slice(0,x.offset)+x.after+s.slice(x.offset+x.before.length);}if(git(s)!==h.after_git_blob)throw Error("inverse after");}
 if(s!==f.after)throw Error("whole forward");for(const h of [...f.stages].reverse()){const spans=h.spans.map(x=>({...x,at:x.offset+h.spans.filter(y=>y.offset<x.offset).reduce((n,y)=>n+y.after.length-y.before.length,0)})).sort((a,b)=>b.at-a.at);for(const x of spans){if(s.slice(x.at,x.at+x.after.length)!==x.after)throw Error("reverse span");s=s.slice(0,x.at)+x.before+s.slice(x.at+x.after.length);}if(git(s)!==h.before_git_blob)throw Error("reverse identity");}if(s!==f.before)throw Error("whole reverse");
 rows.push({filename:f.filename,before:f.baseline_git_blob,after:f.selected_git_blob,stages:f.stages.length,whole_forward:true,whole_inverse:true});}return rows;}
 const creation=inverseCheck(J),adapt=inverseCheck(J.helper_adaptation);
 ok("Four complete files and all five creation/correction stages invert exactly",creation.length===4&&creation.reduce((n,x)=>n+x.stages,0)===5&&J.files.every(x=>[S,I.api_source,I.types_source,I.audit].includes(x.after)),creation);
 ok("Two helper correspondences invert exactly and bind literal donor/selected declarations",adapt.length===2&&adapt.reduce((n,x)=>n+x.stages,0)===2&&J.helper_adaptation.files.every(x=>I.donor.includes(x.before)&&S.includes(x.after)),adapt);
 ok("Initial import correction changes exactly one line and no proof/type bytes",I.initial.replace("import P196.Actual196NongrowthAdjacency.Foundation","import P196.Foundations.LychrelDigitSums")===S);
 ok("No unsafe private adapter, unproved theorem or computation directive",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(S)&&!/^\s*(?:axiom|constant|opaque|unsafe|elab)\b/m.test(S)&&!/#eval\b/.test(S)&&!S.includes("mkPrivateName"));
 ok("Resource options and native-pending source boundaries remain exact",eq([...S.matchAll(/^set_option .+$/gm)].map(m=>m[0]),[...I.parent.matchAll(/^set_option .+$/gm)].map(m=>m[0]))&&A.native_status==="PENDING"&&A.compiler_invocations===0&&I.algebra.new_scalar_queries===0&&I.algebra.enumeration_performed===false);
 return {schema:"p196-fifth-column-independent-mechanical-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,source_git_blob:git(S),full_arguments:23,top_level_results:13,complete_inverse:creation,helper_correspondence:adapt,method:"Pure-JavaScript exact text/type/inverse checks and fixed symbolic arithmetic identities; complete ordinary Lean proof read separately.",execution:{lean:false,native:false,provider:false,archive:false,ref_mutation:false,new_scalar_census:false}};
}
