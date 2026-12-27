const H=(()=>{
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);




function review(I){
  const checks=[],findings=[],C=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(name,passed,evidence)=>{checks.push({name,passed:!!passed,...(evidence===undefined?{}:{evidence})});if(!passed)throw Error("independent check: "+name);};
  const pins={};
  for(const[k,raw]of Object.entries(I.raws)){pins[k]=H.textPin(raw);for(const p of["bytes","sha256","git_blob"])ck("exact input "+k+" "+p,pins[k][p]===I.pins[k][p]);}
  const P=JSON.parse(I.raws.packet),S=I.raws.source,A=I.raws.audit,E=JSON.parse(I.raws.metadata),D=JSON.parse(I.raws.fixed_data),AR=JSON.parse(I.raws.author_report),AI=JSON.parse(I.raws.author_inputs),R=JSON.parse(I.raws.author_reproduction),F=AI.foundation,seedReport=JSON.parse(AI.seed_report),W=seedReport.witnesses[0],module=I.expected_module;
  for(const [raw,p,label]of[[S,P.source,"source"],[A,P.audit,"audit"],[F,P.foundation,"Foundation"],[AI.seed_report,P.finite_data_authority,"saved finite DATA"]])for(const k of["bytes","sha256","git_blob"])ck("packet "+label+" "+k,H.textPin(raw)[k]===p[k]);
  for(const[name,key]of[["Actual196ModularPhase.lean.txt","source"],["ImportedAudit.lean.txt","audit"],["ENDPOINTS.json","metadata"],["FIXED_MODULAR_DATA.json","fixed_data"],["AUTHOR_REPORT.json","author_report"],["INPUTS.json","author_inputs"],["REPRODUCTION.json","author_reproduction"]]){const f=P.files.find(f=>f.name===name);ck("packet member "+name,!!f&&eq(f.pin,pins[key]));}
  ck("packet module and full inventory",P.module===module&&P.full_endpoints===5&&eq(P.arities,I.expected_arities));
  ck("only Foundation source import",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
  ck("audit imports only target",eq([...A.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
  ck("correct lexical scopes",S.includes("open DecimalDigits FoldedDecimal")&&S.includes("namespace "+module)&&S.includes("end "+module));
  ck("native pending remains explicit",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_verification==="PENDING"&&E.native_runs===0&&AR.native_runs===0);
  ck("author review separate and not rerun",AR.passed===181&&Array.isArray(AR.findings)&&AR.findings.length===12&&R.author_checks===181);
  ck("source contains no unsupported proof admission",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac|implemented_by)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")));
  ck("safe unchanged options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>S.includes("set_option "+x)&&A.includes("set_option "+x)));
  const publicNames=[...S.matchAll(/^theorem (\w+)\b/gm)].map(m=>m[1]);ck("all five public endpoints exact",eq(publicNames,I.expected_endpoints));
  const examples=[...A.matchAll(/^example\b/gm)],endpointTable=[];
  ck("exactly five full imported examples",examples.length===5);
  for(let i=0;i<I.expected_endpoints.length;i++){
    const name=I.expected_endpoints[i],sig=U.signature(S,name),au=U.signature(A.slice(examples[i].index),"","example"),meta=E.endpoints[i];
    ck("public explicit arity "+name,sig.names.length===I.expected_arities[i]);
    ck("metadata complete header "+name,C(sig.header)===C(meta.complete_public_header));
    ck("metadata exact names "+name,meta.name===module+"."+name&&eq(meta.arguments,sig.names)&&meta.argument_count===sig.names.length);
    ck("complete audit type "+name,C(au.source_type.split(module+".").join(""))===C(sig.source_type));
    const auditBlock=A.slice(examples[i].index,i+1<examples.length?examples[i+1].index:A.length);
    ck("audit complete application "+name,C(auditBlock).includes("exact"+module+"."+name+sig.names.join("")));
    ck("source and audit axiom queries "+name,S.includes("#print axioms "+name)&&A.includes("#print axioms "+module+"."+name));
    endpointTable.push({name:module+"."+name,explicit_arguments:sig.names.length,arguments:sig.names,complete_source_header:sig.header,complete_type:sig.source_type,audit_type:au.source_type});
  }
  const apiSpecs=[
    ["Lychrel196.step_mod9","step_mod9","step n % 9 = (2 * n) % 9"],
    ["AstraModular.step_mod99","step_mod99","step n % 99 = ((if L % 2 = 0 then 11 else 2) * n) % 99"],
    ["AstraModular.orbit_mod11_eq_zero_of_six_le","orbit_mod11_eq_zero_of_six_le","orbit n k % 11 = 0"],
    ["FoldedDecimal.step_eq_word_value","step_eq_word_value","Lychrel196.step n = value q L"]
  ];
  const apiTable=[];
  for(const[qualified,name,contract]of apiSpecs){const d=U.decl(F,name),sig=U.signature(F,name);ck("Foundation API exact contract "+qualified,C(sig.returnType)===C(contract));ck("Foundation API body present "+qualified,F.includes(d.trimEnd()));apiTable.push({name:qualified,pin:H.textPin(d),body:d,explicit_arguments:sig.names.length});}
  const canAt=F.indexOf("def Canonical "),can=F.slice(canAt,F.indexOf("\n\n",canAt));
  ck("Canonical exact value projection",C(can).includes("0<L∧(∀i,i<L→di≤9)∧0<d(L-1)∧valuedL=n"));
  ck("orbit successor is definitionally step",C(F).includes("deforbit(n:Nat):Nat→Nat|0=>n|k+1=>step(orbitnk)"));
  ck("mod-of-divisor API is used in held Foundation",F.includes("Nat.mod_mod_of_dvd _ hM"));
  function parsePhase(name){const d=U.decl(S,name),pairs=[...d.matchAll(/\|\s*(\d+|_)\s*=>\s*(\d+)/g)].map(m=>[m[1],Number(m[2])]);ck(name+" exact six-way domain",C(d).includes("matcht%6with")&&eq(pairs.map(p=>p[0]),["0","1","2","3","4","_"]));return pairs.map(p=>p[1]);}
  const nine=parsePhase("nineResidue"),nn=parsePhase("ninetyNineResidue");
  ck("mod9 base equals original196",nine[0]===196%9);
  ck("mod9 six-class table has unique residues",new Set(nine).size===6&&eq([...nine].sort((a,b)=>a-b),[1,2,4,5,7,8]));
  const crtTable=[],timeTable=[];
  for(let r=0;r<6;r++){
    ck("exact mod9 recurrence phase "+r,nine[(r+1)%6]===(2*nine[r])%9);
    const candidates=Array.from({length:99},(_,n)=>n).filter(n=>n%9===nine[r]&&n%11===0);
    ck("complete bounded CRT uniqueness phase "+r,candidates.length===1&&candidates[0]===nn[r],{all_candidates:candidates});
    ck("packet and fixed DATA phase "+r,eq(P.phase_table[r],{time_mod6:r,mod9:nine[r],mod11:0,mod99:nn[r]})&&eq(P.phase_table[r],D.phase_table[r]));
    ck("late phase double recurrence "+r,nn[(r+1)%6]===2*nn[r]%99);
    crtTable.push({r,mod9:nine[r],mod11:0,unique_mod99:nn[r],domain:"all integers 0 <= residue < 99",candidates});
    const shift=s=>({q_coefficient:1,q_shift:Math.floor((r+s)/6),remainder:((r+s)%6+6)%6});
    const x=shift(-12),fold=shift(-11),next=shift(1);
    ck("symbolic t-12 phase at "+r,x.q_shift===-2&&x.remainder===r);
    ck("symbolic t-11 following phase at "+r,fold.remainder===next.remainder&&fold.q_shift===next.q_shift-2);
    ck("all t>=18 imply late X and folded times phase "+r,6*(3+x.q_shift)+x.remainder>=6&&6*(3+fold.q_shift)+fold.remainder>=6);
    ck("all t>=12 preserve subtraction without saturation phase "+r,6*(2+x.q_shift)+x.remainder>=0);
    timeTable.push({r,normal_form:"t = 6*q + r",for_t_ge_18:"q >= 3",X:x,folded:fold,next,for_t_ge_12:"q >= 2"});
  }
  ck("mod99 conclusion is restricted to t>=6",C(U.signature(S,"late_actual196_residue_ninety_nine").binderText).includes("(ht:6≤t)"));
  ck("early residue is not silently late-table",196%99!==nn[0]);
  const rec=C(U.decl(S,"nine_residue_next")),nineProof=C(U.decl(S,"actual196_residue_nine")),late=C(U.decl(S,"late_actual196_residue_ninety_nine")),transport=C(U.decl(S,"actual_X_modular_transport")),phase=C(U.decl(S,"finite_seed_actual_time_phase"));
  ck("recurrence uses complete mod6 split",rec.includes("havehNext:(t+1)%6=(t%6+1)%6:=byomega")&&rec.includes("rcaseshCaseswithh|h|h|h|h|h"));
  ck("mod9 proof uses induction and accepted step law",nineProof.includes("inductiontwith|zero=>decide|succtih=>")&&nineProof.includes("rw[Lychrel196.step_mod9,Nat.mul_mod,ih]")&&nineProof.includes("exact(nine_residue_nextt).symm"));
  ck("CRT proof has exact 9-divisor projection",late.includes("Nat.mod_mod_of_dvd_(bydecide:9∣99)")&&late.includes("exactactual196_residue_ninet"));
  ck("CRT proof has exact late11 hypothesis",late.includes("Nat.mod_mod_of_dvd_(bydecide:11∣99)")&&late.includes("AstraModular.orbit_mod11_eq_zero_of_six_le196t(bydecide)ht"));
  ck("CRT proof uses canonical residue range",late.includes("havehBound:Lychrel196.orbit196t%99<99:=Nat.mod_lt_(bydecide)")&&late.includes("all_goalsomega"));
  ck("transport retains SAME canonical X",C(U.signature(S,"actual_X_modular_transport").binderText)==="(t:Nat)(x:Nat→Nat)(T:Nat)(hx:Canonical(Lychrel196.orbit196(t-12))xT)(ht:18≤t)");
  ck("transport phase equations exact",transport.includes("havehPhase:(t-12)%6=t%6:=byomega")&&transport.includes("havehFollowingPhase:(t-11)%6=(t+1)%6:=byomega"));
  ck("folded transport is actual same-word Foundation call",transport.includes("step_eq_word_value(Lychrel196.orbit196(t-12))x(columnSumxT)Thx(fun__=>rfl)"));
  ck("folded transport uses exact adjacent time identity",transport.includes("rw[←hStep]")&&transport.includes("changeLychrel196.orbit196((t-12)+1)=Lychrel196.orbit196(t-11)")&&transport.includes("rw[show(t-12)+1=t-11byomega]"));
  ck("all three state residues use Canonical value identity",(transport.match(/rw\[hx\.2\.2\.2\]/g)||[]).length===3);
  ck("all three folded residues use same hFold",(transport.match(/rw\[hFold\]/g)||[]).length===3);
  ck("both late ancestor calls discharge time internally",transport.includes("late_actual196_residue_ninety_nine(t-12)(byomega)")&&transport.includes("late_actual196_residue_ninety_nine(t-11)(byomega)")&&(transport.match(/orbit_mod11_eq_zero_of_six_le/g)||[]).length===2);
  ck("conditional occurrence keeps original196 and guarded subtraction",C(U.signature(S,"finite_seed_actual_time_phase").binderText)==="(t:Nat)(ht:12≤t)(hX:Lychrel196.orbit196(t-12)=10320040000990739990059949959)");
  ck("conditional phase uses only mod9 necessity",phase.includes("havehNine:=actual196_residue_nine(t-12)")&&phase.includes("rw[hX]athNine")&&phase.includes("rw[hSeed]athNine"));
  ck("seed residue7 has exactly phase0",nine.map((v,i)=>v===7?i:-1).filter(i=>i>=0).join(",")==="0");
  ck("conditional phase does not weaken into occurrence",C(U.signature(S,"finite_seed_actual_time_phase").returnType)==="t%6=0");
  ck("all nonzero phases close by numeral mismatch",(phase.match(/simp\[nineResidue,h\]athNine/g)||[]).length===5);
  const finite=U.decl(S,"finite_history_modular_values");
  const literalRows=[...finite.matchAll(/\(\[([0-9,\s]+)\]\s*:\s*List Nat\)\.map\s*\(fun n => n % (3|9|11|99)\)\s*=\s*\[([0-9,\s]+)\]/g)].map(m=>({numbers:m[1].split(",").map(x=>x.trim()),modulus:Number(m[2]),residues:m[3].split(",").map(x=>Number(x.trim()))}));
  ck("finite theorem contains exactly four complete literal maps",literalRows.length===4&&eq(literalRows.map(r=>r.modulus),[3,9,11,99]));
  const nums=W.rows.map(r=>r.integer);ck("saved thirteen integer rows exact",nums.length===13&&D.rows.length===13&&D.rows.every((r,i)=>r.integer===nums[i]&&r.index===i&&r.name===W.rows[i].name));
  for(const list of literalRows){ck("all thirteen constants retained modulus "+list.modulus,eq(list.numbers,nums));ck("literal map independently recomputed modulus "+list.modulus,eq(list.residues,nums.map(n=>Number(BigInt(n)%BigInt(list.modulus)))));}
  const residueRows=[];
  function weighted(q){let v=0n,p=1n;for(const digit of q){v+=BigInt(digit)*p;p*=10n;}return v;}
  for(let i=0;i<13;i++){
    const row=D.rows[i],n=BigInt(nums[i]),q=W.rows[i].q,folded=weighted(q);
    for(const mod of[3,9,11,99])ck("stored integer modulus "+mod+" row "+i,Number(n%BigInt(mod))===row["mod"+mod]);
    ck("stored unit mod9 and late11 row "+i,row.mod9===nine[i%6]&&row.mod11===0&&row.mod99===nn[i%6]&&row.mod3!==0);
    ck("exact stored folded value row "+i,folded.toString()===row.folded_value);
    ck("exact folded three residues row "+i,[9,11,99].every(m=>Number(folded%BigInt(m))===row.folded_moduli["mod"+m]));
    ck("folded next residue phase row "+i,row.folded_moduli.mod9===nine[(i+1)%6]&&row.folded_moduli.mod11===0&&row.folded_moduli.mod99===nn[(i+1)%6]);
    residueRows.push({index:i,name:row.name,integer:row.integer,mod3:row.mod3,mod9:row.mod9,mod11:row.mod11,mod99:row.mod99,folded_value:row.folded_value,folded_residues:row.folded_moduli});
  }
  ck("finite theorem uses ordinary decide only",finite.includes(":= by\n  decide"));
  ck("no finite numeric history asserted by modular endpoint",!/\borbit\b|\bstep\b|\bCanonical\b/.test(U.signature(S,"finite_history_modular_values").returnType));
  ck("exact necessary time phase metadata",D.necessary_current_time_phase===0&&D.required_current_time_lower_bound_for_late_mod99===18);
  findings.push(
    "The only import is the exact retained Foundation; no graph or finite-history module is imported.",
    "All five public headers and literal imported audit examples match completely, with explicit arities1/2/5/3/0.",
    "The mod9 theorem applies to every original196 time and uses the accepted step_mod9 law in a genuine Nat induction.",
    "The six-way residue recurrence is complete and its base is196 mod9=7.",
    "The mod99 theorem explicitly requires time>=6, obtaining mod11 zero from the accepted Foundation theorem.",
    "The two divisor projections and bounded residue<99 make the finite CRT calculation exhaustive.",
    "The available step_mod99 API is preserved as provenance; this source's universal mod99 proof uses mod9 plus late11 and does not require a width-parity assumption.",
    "Canonical X is the SAME actual state at t-12, with no replacement witness or extra width assumption.",
    "The transport guard t>=18 implies both ancestor times t-12 and t-11 lie in the late11 range.",
    "Symbolic Euclidean normal forms cover all unbounded times; they are not bounded time experiments.",
    "The folded word is exactly the next actual numeric state through step_eq_word_value and the explicit adjacent-time equality.",
    "The conditional exact-seed result needs only t>=12 and mod9; it concludes t mod6=0 without asserting occurrence.",
    "All thirteen saved integers and four literal modulus lists were independently evaluated as exact BigInts.",
    "All thirteen weighted folded-word values and their three residues were independently checked from the already saved coefficients; no reverse-add history or graph was rerun.",
    "The finite modular-values endpoint certifies its explicit constants only; canonical/history existence remains in the separate finite witness certificate.",
    "No source correction was identified. Kernel elaboration, actual axiom output and native acceptance remain pending."
  );
  return {schema:"p196-independent-actual196-modular-phase-review-v1",status:"PASS_SOURCE_API_MATH_ONLY",module,source:H.textPin(S),audit:H.textPin(A),packet:H.textPin(I.raws.packet),checks,passed:checks.length,findings,findings_count:findings.length,full_endpoint_table:endpointTable,foundation_api_bindings:apiTable,complete_crt_table:crtTable,symbolic_time_transport:timeTable,fixed_residue_rows:residueRows,source_corrections:[],reviewer_corrections:[],author_review_reused_as_history:{report:H.textPin(I.raws.author_report),checks:181,findings:12,reexecuted:false},qualification:"Independent textual/proof/API and exact finite arithmetic review. No Lean execution or actual196 reachability claim.",operations:I.operations};
}
