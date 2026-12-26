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

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}


function verifyNumericSixthIndependent(a) {
 const checks=[],check=(name,ok,evidence={})=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",...evidence});};
 const s=a.source,api=JSON.parse(a.api_text),ty=JSON.parse(a.types_text),audit=a.audit,d=a.inverse,flat=x=>x.replace(/\s+/g," ").trim(),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const files={"ZeroGapActualTenFourEighteenNineSixthColumnReturn.lean.txt":s,"API.json":a.api_text,"FullTypes.json":a.types_text,"ImportedAudit.lean.txt":audit};
 const pins={"ZeroGapActualTenFourEighteenNineSixthColumnReturn.lean.txt":"3238daa08737b1c5864da2f43373bc4558fb05f8","API.json":"cef5eeeaf080da3c2bc95bccd098a24456a50632","FullTypes.json":"c79188fce2c808b030aea684993cafdaaee58b36","ImportedAudit.lean.txt":"10438469bda616049e83c949ddb8ea57370b88ca"};
 check("Four published complete file identities",Object.entries(pins).every(([k,v])=>git(files[k])===v));
 check("Three exact source dependencies",git(a.parent_source)==="0703376415dc82db585cc9b5b186ca1dfcf58f00"&&git(a.raw_source)==="32885609cf557582f50fb1f4a6770f9d04a38284"&&git(a.raw_fifth_source)==="4975cb965943f3c305bd7b04fd1bb3029e382500");
 check("Exactly two direct project imports",eq([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),api.imports)&&api.imports.length===2);
 check("Exactly two public theorems and one private transport",eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),api.endpoints.map(e=>e.short_name))&&eq([...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["canonical_sixth_of_fifth"]));
 check("Native and acceptance statuses remain pending",api.native_status==="PENDING"&&api.compiler_invocations===0&&api.new_census_queries===0);
 for(const [i,e] of api.endpoints.entries()){
  const old=a.parent_api.endpoints[i].full_public_type;
  check("Public"+i+" complete header matches parent with result rename only",e.full_public_type===old.replaceAll("fifth_column_return","sixth_column_return").replaceAll("CanonicalFourIncomingFifth","CanonicalFourIncomingSixth"));
  check("Public"+i+" source and type snapshot literal boundary",s.includes(e.full_public_type+" := by")&&ty.types[e.name]===e.full_public_type);
  check("Public"+i+" exact full10 imported application",e.explicit_argument_count===10&&e.argument_order.length===10&&audit.includes(e.full_public_type.replace("theorem "+e.short_name,"example")+" := by")&&flat(audit).includes("exact "+e.name+" "+e.argument_order.join(" ")));
 }
 check("Canonical support definition changes only its names",api.full_definitions.CanonicalFourIncomingSixth===a.parent_api.full_definitions.CanonicalFourIncomingFifth.replace("CanonicalFourIncomingFifth","CanonicalFourIncomingSixth").replace("FifthColumnData","SixthColumnData"));
 check("All eight original witness names remain exact",eq(api.witnesses,a.parent_api.witnesses)&&eq(api.witnesses,["a","A","b","B","c","C","v","V"]));
 check("All sixteen canonical and physical facts remain exact",eq(api.retained_fields,a.parent_api.retained_fields)&&api.retained_fields.length===16);
 check("Full old fifth data is the literal first conjunct",api.full_definitions.SixthColumnData==="def SixthColumnData\n    (v c b a : Nat → Nat) (V C B A : Nat) : Prop :=\n  FifthColumnData v c b a V C B A ∧ SixthColumnSplit v c b a V C B A"&&s.includes("V C B A := ⟨hOld, hSplit⟩"));
 const start=s.indexOf("private theorem canonical_sixth_of_fifth"),end=s.indexOf("\ntheorem ",start),body=s.slice(start,end);
 const obtain=/obtain ⟨([\s\S]+?)⟩ := hret/.exec(body),ret=/exact ⟨([\s\S]+?)⟩\s*$/.exec(body.trim());
 const names=x=>x.split(",").map(t=>t.trim()).filter(Boolean),got=names(obtain[1]),returned=names(ret[1]);
 check("All24 original tuple entries return in the identical order",got.length===25&&returned.length===25&&eq(got.slice(0,24),returned.slice(0,24))&&got[24]==="hOld"&&returned[24]==="hSixth");
 check("Actual width guard transports through SAME hAL",body.includes("(by rw [hAL]; exact hL)"));
 check("Four target equations use supplied d and SAME immediate join",Array.from({length:4},(_,i)=>body.includes("((hda "+i+" (by omega)).symm.trans h"+i+")")).every(Boolean));
 const rawArgs="(columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A) V C B A hvAdm hcAdm hbAdm haAdm hVC hCB hBA hvc hcb hba";
 check("All first18 raw arguments map SAME rows widths and joins",flat(body).includes("four_incoming_ten_four_eighteen_nine_sixth_column_return "+rawArgs));
 check("Remaining raw arguments are the original width and four cells",api.private_transport.raw_call_order.length===23&&body.includes("((hda 3 (by omega)).symm.trans h3)).2"));
 check("Only second raw result is attached to retained hOld",body.includes("have hSplit : SixthColumnSplit")&&body.includes("h3)).2")&&body.includes(":= ⟨hOld, hSplit⟩"));
 check("Numeric parent invoked once with unchanged10 arguments",(s.match(/\(four_reverse_add_ten_four_eighteen_nine_fifth_column_return/g)||[]).length===1&&flat(s).includes("n d L hn hd hL h0 h1 h2 h3) hL h0 h1 h2 h3"));
 check("Actual parent invoked once at original k with no extra age",(s.match(/\(actual196_ten_four_eighteen_nine_fifth_column_return/g)||[]).length===1&&s.includes("(hk : 4 ≤ k)")&&flat(s).includes("canonical_sixth_of_fifth (orbit 196 (k-4)) d L (actual196_ten_four_eighteen_nine_fifth_column_return k d L hk hd hL h0 h1 h2 h3) hL h0 h1 h2 h3"));
 check("No representative reselection private import or proof escape",!/\b(?:canonical_exists|Classical\.choose|sorry|admit|axiom|unsafe|native_decide|elab|Lean\.mkPrivateNameCore)\b/.test(s));
 const supporting=[s,a.parent_source,a.raw_source,a.raw_fifth_source];
 check("All six full support definitions bound to actual sources",Object.values(api.full_definitions).length===6&&Object.values(api.full_definitions).every(x=>supporting.some(t=>t.includes(x)))&&eq(api.full_definitions,ty.full_definitions));
 check("Exact source and imported axiom requests",eq([...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),api.endpoints.map(e=>e.short_name))&&eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),api.endpoints.map(e=>e.name)));
 check("Four complete creation forward inverse pairs",d.files.length===4&&d.files.every(f=>{if(f.before!==""||f.baseline_git_blob!==git("")||f.after!==files[f.filename]||f.selected_git_blob!==pins[f.filename]||f.spans.length!==1)return false;const z=f.spans[0];return z.offset===0&&z.before===""&&z.after===f.after&&(f.before.slice(0,z.offset)+z.after+f.before.slice(z.offset+z.before.length))===f.after&&(f.after.slice(0,z.offset)+z.before+f.after.slice(z.offset+z.after.length))===f.before;}));
 let current=d.definition_correspondence.before;const states=[current];
 for(const st of d.definition_correspondence.stages){if(git(current)!==st.before_git_blob)throw Error("Definition before");for(const z of st.spans){if(current.slice(z.offset,z.offset+z.before.length)!==z.before)throw Error("Definition old");current=current.slice(0,z.offset)+z.after+current.slice(z.offset+z.before.length);}if(git(current)!==st.after_git_blob)throw Error("Definition after");states.push(current);}
 check("Two definition stages exactly forward",states.length===3&&current===d.definition_correspondence.after&&current===api.full_definitions.CanonicalFourIncomingSixth);
 for(const st of d.definition_correspondence.stages.slice().reverse()){for(const z of st.spans.slice().reverse()){if(current.slice(z.offset,z.offset+z.after.length)!==z.after)throw Error("Definition new");current=current.slice(0,z.offset)+z.before+current.slice(z.offset+z.after.length);}if(git(current)!==st.before_git_blob)throw Error("Definition inverse");}
 check("Two definition stages exactly inverse to parent",current===a.parent_api.full_definitions.CanonicalFourIncomingFifth&&a.parent_source.includes(current));
 return {schema:"p196-canonical104189-sixth-independent-checks-v1",status:"PASS_SOURCE_ONLY",checks,passed:checks.length,typed_map:{witnesses:got.slice(0,8),retained_fact_names:got.slice(8,24),kept_fifth:"hOld",appended:"hSplit",raw_arguments:23,public_arguments:[10,10]},native:"PENDING",scope:"Full source/API/audit/inverse review only; no arithmetic census, Lean, native, controller, provider or ref action."};
}
