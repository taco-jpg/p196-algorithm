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




function buildYObstruction(I) {
 const checks=[];const ck=(name,v,evidence=null)=>{checks.push({name,passed:!!v,evidence});if(!v)throw new Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),lst=a=>"["+a.join(",")+"]";
 for(const [pin,key] of [["target_source","target_source_raw"],["target_packet","target_packet_raw"],["target_witness","target_witness_raw"],["prior_obstruction_source","prior_obstruction_source_raw"],["foundation","foundation_raw"],["data_report","data_report_raw"],["data_reproduction","data_reproduction_raw"]])
  ck("Exact whole input "+pin,H.textPin(I[key]).git_blob===I.pins[pin].git_blob);
 const D=JSON.parse(I.data_report_raw),W=JSON.parse(I.target_witness_raw),target=W.rows[0].q,Y=W.rows[0].integer;
 ck("Same whole qY target",eq(D.target,target)&&D.target_width===53&&target.length===53&&target[26]===16);
 ck("Both finite cases have zero predecessors",D.cases.every(c=>c.number_predecessor_words==="0"));
 const ng=D.cases.find(c=>c.overflow===0),gr=D.cases.find(c=>c.overflow===1);
 ck("Exact two possible predecessor widths",ng.predecessor_width===53&&gr.predecessor_width===52);
 ck("NG one half path and no center",ng.layers.length===27&&ng.layers.every(l=>l.states.length===1)&&ng.transitions.length===26&&ng.transitions.every(t=>t.edges.length===1)&&ng.center_acceptances.length===0);
 ck("G dies at column1",gr.first_empty_target_column===1&&gr.transitions[0].edges.length===2&&gr.transitions[1].edges.length===0);
 for(const name of I.helper_names)ck("Literal retained helper "+name,I.helpers[name]===U.decl(I.prior_obstruction_source_raw,name));
 const cert=[];
 for(let i=0;i<26;i++){
  const before=ng.layers[i].states[0],after=ng.layers[i+1].states[0],e=ng.transitions[i].edges[0];
  ck("Exact NG coefficient "+i,e.coefficient===ng.layers[26].states[0].first_prefix[i]);
  ck("Actual low carry/output "+i,e.coefficient+before.a===e.low_digit+10*after.a);
  ck("Actual reflected carry/output "+i,e.coefficient+after.b===e.high_digit+10*before.b);
  ck("Actual emitted target "+i,e.low_digit+e.high_digit===target[i]&&e.emission===target[i]);
  ck("All actual bits and digits "+i,[before.a,before.b,after.a,after.b].every(v=>v===0||v===1)&&0<=e.low_digit&&e.low_digit<=9&&0<=e.high_digit&&e.high_digit<=9);
  cert.push({index:i,target:target[i],coefficient:e.coefficient,low:before.a,back:before.b,next_low:after.a,next_back:after.b,low_digit:e.low_digit,back_digit:e.high_digit});
 }
 const end=ng.layers[26].states[0];
 ck("Center carry pair11",end.a===1&&end.b===1);
 ck("Center forced coefficient17 is odd",target[26]/2+10*end.b-end.a===17&&17%2===1);
 ck("Displayed literal has leading5/unit0",W.rows[0].digits[0]===0&&W.rows[0].digits.at(-1)===5);
 const word=lst(target),mod=I.module,parent="P196.Direct196Nongrowth.GroupThreeFourteenRowModNinetyNineWitness";
 const growType="(q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 2 ≤ L)\n"+
  "    (hg : carry q L = 1)\n"+
  "    (hp : [nextColumns q L 0,nextColumns q L 1] = [5,2]) : False";
 const grow="theorem growing_five_two_prefix_impossible\n    "+growType+" := by\n"+
  "  have h0 := congrArg (fun xs : List Nat => xs[0]!) hp\n"+
  "  change nextColumns q L 0 = 5 at h0\n"+
  "  have h1 := congrArg (fun xs : List Nat => xs[1]!) hp\n"+
  "  change nextColumns q L 1 = 2 at h1\n"+
  "  have hOuter := next_column_overflow_outer q L ha.1 hg\n"+
  "  have hBack := back_column_equation q L 0 ha.2.2.2.1 ha.1\n"+
  "  change backOutput q L 0 + 10 * backCarry q L 0 = q 0 + backCarry q L 1 at hBack\n"+
  "  have hBack0 : backCarry q L 0 = 1 := by\n"+
  "    simpa only [backCarry, Nat.sub_zero] using hg\n"+
  "  have hBack1 := back_bit q L 1 ha\n"+
  "  have hLow1 := low_bit q L 1 ha (by omega)\n"+
  "  have hQ0 : q 0 = 14 := by omega\n"+
  "  have hEmit := g_emission q L 1 (by decide) (by omega) hg\n"+
  "  change nextColumns q L 1 = output q 1 + backOutput q L 0 at hEmit\n"+
  "  omega\n";
 let ngProof="private theorem nongrowing_center_impossible\n"+
  "    (q : Nat → Nat) (ha : Admissible 53 q) (hg : carry q 53 = 0)\n"+
  "    (hp : (List.range 53).map (nextColumns q 53) = "+word+") : False := by\n"+
  "  have hLow0 : carry q 0 = 0 := rfl\n"+
  "  have hBack0 : backCarry q 53 0 = 0 := by\n"+
  "    simpa only [backCarry, Nat.sub_zero] using hg\n";
 for(const c of cert){const i=c.index,j=i+1;
  ngProof+="  have hOut"+i+" := congrArg (fun xs : List Nat => xs["+i+"]!) hp\n"+
   "  change nextColumns q 53 "+i+" = "+c.target+" at hOut"+i+"\n"+
   "  have hStep"+i+" : q "+i+" = "+c.coefficient+" ∧ carry q "+j+" = "+c.next_low+" ∧ backCarry q 53 "+j+" = "+c.next_back+" := by\n"+
   "    have hRelation := ng_relation q 53 "+i+" ha (by decide) hg\n"+
   "    change nextColumns q 53 "+i+" + 10 * (carry q "+j+" + backCarry q 53 "+i+") =\n"+
   "      2 * q "+i+" + carry q "+i+" + backCarry q 53 "+j+" at hRelation\n"+
   "    have hLower := low_bounds q "+i+"\n"+
   "    change 10 * carry q "+j+" ≤ q "+i+" + carry q "+i+" ∧\n"+
   "      q "+i+" + carry q "+i+" ≤ 10 * carry q "+j+" + 9 at hLower\n"+
   "    have hUpper := back_bounds q 53 "+i+" ha (by decide)\n"+
   "    change 10 * backCarry q 53 "+i+" ≤ q "+i+" + backCarry q 53 "+j+" ∧\n"+
   "      q "+i+" + backCarry q 53 "+j+" ≤ 10 * backCarry q 53 "+i+" + 9 at hUpper\n"+
   "    have hLowBit := low_bit q 53 "+j+" ha (by decide)\n"+
   "    have hBackBit := back_bit q 53 "+j+" ha\n"+
   "    omega\n"+
   "  rcases hStep"+i+" with ⟨hQ"+i+", hLow"+j+", hBack"+j+"⟩\n";
 }
 ngProof+="  have hCenter := congrArg (fun xs : List Nat => xs[26]!) hp\n"+
  "  change nextColumns q 53 26 = 16 at hCenter\n"+
  "  have hEmission := ng_emission q 53 26 hg\n"+
  "  change nextColumns q 53 26 = output q 26 + output q 26 at hEmission\n"+
  "  have hColumn := column_equation q 26\n"+
  "  change output q 26 + 10 * carry q 27 = q 26 + carry q 26 at hColumn\n"+
  "  have hCarry27 : carry q 27 = 1 := by\n"+
  "    simpa only [backCarry] using hBack26\n"+
  "  have hOdd : q 26 = 17 := by omega\n"+
  "  have hEven := ha.2.2.2.2 26 (by decide) (by decide)\n"+
  "  exact (by decide : (17 : Nat) % 2 ≠ 0)\n"+
  "    ((congrArg (fun v : Nat => v % 2) hOdd).symm.trans hEven)\n";
 const wholeType="(q : Nat → Nat) (L : Nat) (ha : Admissible L q)\n"+
  "    (hWidth : nextWidth q L = 53)\n"+
  "    (hWord : (List.range 53).map (nextColumns q L) = "+word+") : False";
 const whole="theorem whole_y_word_no_folded_predecessor\n    "+wholeType+" := by\n"+
  "  have hBound := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)\n"+
  "  have hCases : carry q L = 0 ∨ carry q L = 1 := by omega\n"+
  "  rcases hCases with hg | hg\n"+
  "  · have hL : L = 53 := by simpa [nextWidth, hg] using hWidth\n"+
  "    subst L\n    exact nongrowing_center_impossible q ha hg hWord\n"+
  "  · have hLength : L + 1 = 53 := by simpa [nextWidth, hg] using hWidth\n"+
  "    have hL : 2 ≤ L := by omega\n"+
  "    have h0 := congrArg (fun xs : List Nat => xs[0]!) hWord\n"+
  "    change nextColumns q L 0 = 5 at h0\n"+
  "    have h1 := congrArg (fun xs : List Nat => xs[1]!) hWord\n"+
  "    change nextColumns q L 1 = 2 at h1\n"+
  "    have hPrefix : [nextColumns q L 0,nextColumns q L 1] = [5,2] := by rw [h0, h1]\n"+
  "    exact growing_five_two_prefix_impossible q L ha hL hg hPrefix\n";
 const numericType=": ¬ ∃ (n : Nat) (e : Nat → Nat), 0 < n ∧\n"+
  "      Canonical (Lychrel196.step n) e 53 ∧\n"+
  "      (List.range 53).map (columnSum e 53) = "+word;
 const indices=Array.from({length:53},(_,i)=>i);
 const numeric="theorem whole_y_word_no_numeric_predecessor\n    "+numericType+" := by\n"+
  "  rintro ⟨n, e, hn, he, hWord⟩\n"+
  "  obtain ⟨d, L, hc⟩ := canonical_exists n hn\n"+
  "  have ha : Admissible L (columnSum d L) :=\n"+
  "    NormalizationBridge.canonical_admissible n d L hc\n"+
  "  obtain ⟨f, hf, hRep⟩ := representation_next n d (columnSum d L) L hc (fun _ _ => rfl)\n"+
  "  have hWidth : nextWidth (columnSum d L) L = 53 :=\n"+
  "    (DecimalQuantitativeMass.decimalLength_of_canonical\n"+
  "      (Lychrel196.step n) f (nextWidth (columnSum d L) L) hf).symm.trans\n"+
  "      (DecimalQuantitativeMass.decimalLength_of_canonical (Lychrel196.step n) e 53 he)\n"+
  "  have hf53 : Canonical (Lychrel196.step n) f 53 := by simpa only [hWidth] using hf\n"+
  "  have hRep53 : ∀ i, i < 53 → columnSum f 53 i = nextColumns (columnSum d L) L i := by\n"+
  "    simpa only [hWidth] using hRep\n"+
  "  have hSame : ∀ i, i < 53 → columnSum f 53 i = columnSum e 53 i :=\n"+
  "    (ReverseAddInverse.same_width_step_eq_iff_pair_sums (Lychrel196.step n)\n"+
  "      (Lychrel196.step n) f e 53 hf53 he).mp rfl\n"+
  "  have hNext : ∀ i, i < 53 → nextColumns (columnSum d L) L i = columnSum e 53 i := by\n"+
  "    intro i hi\n    exact (hRep53 i hi).symm.trans (hSame i hi)\n"+
  "  have hMap : (List.range 53).map (nextColumns (columnSum d L) L) =\n"+
  "      (List.range 53).map (columnSum e 53) := by\n"+
  "    change "+lst(indices.map(i=>"nextColumns (columnSum d L) L "+i))+" =\n"+
  "      "+lst(indices.map(i=>"columnSum e 53 "+i))+"\n"+
  "    rw ["+indices.map(i=>"hNext "+i+" (by decide)").join(",")+"]\n"+
  "  exact whole_y_word_no_folded_predecessor (columnSum d L) L ha hWidth (hMap.trans hWord)\n";
 const literalType=": ¬ ∃ n : Nat, Lychrel196.step n = "+Y;
 const literal="theorem displayed_y_no_numeric_predecessor\n    "+literalType+" := by\n"+
  "  rintro ⟨n, hStep⟩\n"+
  "  by_cases hZero : n = 0\n"+
  "  · subst n\n    exact (by decide : Lychrel196.step 0 ≠ "+Y+") hStep\n"+
  "  · have hn : 0 < n := by omega\n"+
  "    have hRow := "+parent+".complete_fourteen_row_mod99_realization.1\n"+
  "    have hCan : Canonical (Lychrel196.step n) "+parent+".digitsY 53 := by\n"+
  "      simpa only [hStep] using hRow.1\n"+
  "    exact whole_y_word_no_numeric_predecessor\n"+
  "      ⟨n, "+parent+".digitsY, hn, hCan, hRow.2.2.1⟩\n";
 const endpoints=[
  {short:"growing_five_two_prefix_impossible",args:["q","L","ha","hL","hg","hp"],type:growType},
  {short:"whole_y_word_no_folded_predecessor",args:["q","L","ha","hWidth","hWord"],type:wholeType},
  {short:"whole_y_word_no_numeric_predecessor",args:[],type:numericType},
  {short:"displayed_y_no_numeric_predecessor",args:[],type:literalType}
 ];
 const source="import "+parent+"\n\n/-!\nSOURCE_ONLY_UNCOMPILED. The earlier fourteen-row forward certificate is unchanged.\n"+
  "This module excludes every admissible predecessor of its one complete qY word.\n"+
  "Growth is ruled out already by folded prefix[5,2]. Nongrowth at width53\n"+
  "forces the center coefficient17, contrary to the admissible even center.\n"+
  "Every positive numeric predecessor and every canonical split are covered;\n"+
  "the displayed Y is a closed corollary, including the zero input case.\n"+
  "No exclusion of all group3 words or actual196 first-hit theorem is asserted.\n-/\n"+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
  "open DecimalDigits FoldedDecimal DecimalZeroGap\nnamespace "+mod+"\n\n"+
  I.helper_names.map(n=>I.helpers[n]).join("\n")+"\n"+grow+"\n"+ngProof+"\n"+whole+"\n"+numeric+"\n"+literal+"\n"+
  endpoints.map(e=>"#print axioms "+e.short).join("\n")+"\nend "+mod+"\n";
 const audit="import "+mod+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap\n\n"+
  endpoints.map(e=>"example "+e.type+" := by\n  exact "+mod+"."+e.short+(e.args.length?" "+e.args.join(" "):"")+"\n\n#print axioms "+mod+"."+e.short).join("\n\n")+"\n";
 for(const e of endpoints){
  const s=U.signature(source,e.short);
  ck("Exact public argument list "+e.short,eq(s.names,e.args));
  ck("Whole literal audit "+e.short,audit.includes("example "+e.type+" := by"));
  ck("Qualified axiom audit "+e.short,audit.includes("#print axioms "+mod+"."+e.short));
  e.name=mod+"."+e.short;e.complete_public_header=s.header;
 }
 ck("All seven helpers remain literal",I.helper_names.every(n=>U.decl(source,n)===I.helpers[n]));
 ck("All26 actual coefficient and next-carry claims retained",cert.every(c=>source.includes("q "+c.index+" = "+c.coefficient+" ∧ carry q "+(c.index+1)+" = "+c.next_low+" ∧ backCarry q 53 "+(c.index+1)+" = "+c.next_back)));
 ck("Actual middle reflected carry is identified",source.includes("have hCarry27 : carry q 27 = 1"));
 ck("Actual Admissible center parity is used",source.includes("ha.2.2.2.2 26 (by decide) (by decide)"));
 ck("Any canonical split is transported",source.includes("ReverseAddInverse.same_width_step_eq_iff_pair_sums")&&source.includes("DecimalQuantitativeMass.decimalLength_of_canonical"));
 ck("All53 transported columns are explicit",indices.every(i=>source.includes("hNext "+i+" (by decide)")));
 ck("Source has no oracle or placeholder",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)\b/m.test(source));
 ck("Existing positive certificate is an unchanged dependency",source.startsWith("import "+parent+"\n")&&!source.includes("def digitsY"));
 const findings=[
  "The exact same complete53-column qY word from the positive fourteen-row history is fixed.",
  "The displayed literal Y obstruction and the stronger any-canonical-split obstruction are distinct scopes.",
  "The growing[5,2] prefix is impossible at every admissible predecessor width at least2.",
  "The growing proof uses the accepted actual overflow outer equation and delayed reflected emission.",
  "The whole-word nongrowing branch internally forces predecessor width53.",
  "All26 successive low/reflected carry states are derived from actual column equations and quotient bounds.",
  "The complete forced half-word is retained as a reproducible certificate.",
  "The middle target16 with incoming and outgoing carry1 forces predecessor coefficient17.",
  "Admissible width53 supplies the actual even center, yielding contradiction.",
  "The generic fixed-word theorem covers both possible widths without a modular filter.",
  "The numeric theorem quantifies every positive predecessor and every canonical successor split.",
  "The zero numeric input is explicitly excluded in the displayed-Y corollary.",
  "All seven private emission/bound helpers are literal from the independently reviewed prior obstruction.",
  "The source contains no graph search, transition census, numerical oracle or assumed completeness axiom.",
  "The previous fourteen-row forward certificate remains unchanged and valid as a separate statement.",
  "This is source-only; no actual196 first-hit result, global group3 exclusion or native verification is claimed."
 ];
 const certificate={schema:"p196-qY-fixed-center-certificate-v1",target_word:target,nongrowing_width:53,steps:cert,center:{index:26,low:1,back:1,emitted:16,output_digit:8,forced_coefficient:17,required_even:true},growing_width:52,growing_outer_edges:gr.transitions[0].edges,growing_next_edges:[],literal_Y:Y};
 const metadata={schema:"p196-qY-obstruction-endpoints-v1",module:mod,status:"SOURCE_ONLY_UNCOMPILED",literal_imports:[parent],full_endpoints:4,arities:[6,5,0,0],source:H.textPin(source),audit:H.textPin(audit),endpoints:endpoints.map(e=>({name:e.name,arguments:e.args,argument_count:e.args.length,complete_type:e.type,complete_public_header:e.complete_public_header,literal_audit_example:"example "+e.type+" := by\n  exact "+e.name+(e.args.length?" "+e.args.join(" "):"")}))};
 const report={schema:"p196-qY-obstruction-author-review-v1",status:"PASS_AUTHOR_SOURCE_ONLY",checks,passed:checks.length,findings,findings_count:findings.length,source:H.textPin(source),audit:H.textPin(audit),full_endpoint_table:metadata.endpoints,certificate:H.textPin(U.json(certificate)),scope:I.source_scope,operations:I.operations};
 const provenance={schema:"p196-qY-obstruction-provenance-v1",pins:I.pins,helpers:I.helper_names.map(n=>({name:n,pin:H.textPin(I.helpers[n]),source:I.pins.prior_obstruction_source})),data_is_provenance_not_a_Lean_assumption:true,source_status:"SOURCE_ONLY_UNCOMPILED"};
 return{source,audit,metadata,report,files:{"GroupThreeYWholeWordPredecessorObstruction.lean":source,"ImportedAudit.lean":audit,"ENDPOINTS.json":U.json(metadata),"AUTHOR_REVIEW.json":U.json(report),"CENTER_CERTIFICATE.json":U.json(certificate),"PROVENANCE.json":U.json(provenance)}};
}
