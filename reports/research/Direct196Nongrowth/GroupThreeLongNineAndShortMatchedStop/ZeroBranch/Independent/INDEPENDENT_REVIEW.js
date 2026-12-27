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




return function independentBackZeroReview(I) {
  const checks=[], findings=[], trace=[];
  const norm=s=>s.replace(/\s+/g," ").trim();
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(name,ok,evidence){if(!ok)throw Error(name);checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});}
  const s=I.bodies.source, audit=I.bodies.audit, meta=JSON.parse(I.bodies.metadata), packet=JSON.parse(I.bodies.packet), recipe=JSON.parse(I.bodies.author_reproduction), foundation=I.bodies.foundation;
  for(const [name,raw] of Object.entries(I.bodies))check("Whole input pin: "+name,equal(H.textPin(raw),I.pins[name]),I.pins[name]);
  check("Exact repository source owner",I.pins.source.git_blob==="b395abde067d5cc9df15b336e2e87f4f709b3a21");
  check("Exact complete literal audit owner",I.pins.audit.git_blob==="861d4b7c27b61c5a72cbb702327240db744a9fb8");
  check("Foundation identity is accepted module",I.pins.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&equal([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[I.expected_import]));
  check("Current source namespace",s.includes("namespace "+I.expected_module+"\n")&&s.trimEnd().endsWith("end "+I.expected_module));
  check("Current source closes delimiters",U.balanced(s));
  check("Current literal audit closes delimiters",U.balanced(audit));
  const cleaned=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("No placeholder or unchecked proof mechanism",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(cleaned));
  check("No unbound Foundation alias",!s.includes("import P196.Direct196Nongrowth.Foundation"));
  for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("Exact source option: "+opt,s.includes(opt+"\n"));
  check("Required lexical scopes explicit",s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
  check("Only two public endpoints",equal([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),I.endpoints.map(x=>x.name)));
  check("Exactly seven primitive helpers and ten frame lemmas",equal([...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),I.primitive_names.concat(I.frames.map(x=>"frame_"+x.name))));
  for(const name of I.primitive_names){
    const cur=U.decl(s,name),old=U.decl(I.bodies.donor,name);
    check("Literal previously reviewed primitive: "+name,cur===old,H.textPin(cur));
  }
  check("Prior substantive source review reused without execution",I.reuse.primitive_donor_review.checks===1606&&I.reuse.primitive_donor_review.findings===20&&I.pins.donor.git_blob==="066e8fe4d6baf01518d0b9e0a78f5439351d70e7");
  const foundationApis=[
    ["carry_bounded","carry q i ≤ 1"],
    ["output_bounded","output q i ≤ 9"],
    ["folded_carry_transition","carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
    ["back_column_equation","backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)"],
    ["next_column_overflow_outer","nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"],
    ["next_column_overflow_interior","q i + q (i - 1) + carry q i + carry q (L - i)"],
    ["next_column_no_overflow","2 * q i + carry q i + carry q (L - 1 - i)"],
    ["admissible_next","Admissible (nextWidth q L) (nextColumns q L)"],
    ["nextWidth","if carry q L = 0 then L else L + 1"],
    ["iterPairs","(nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)"]
  ];
  for(const [name,formula] of foundationApis)check("Exact held public Foundation API: "+name,U.decl(foundation,name).includes(formula),{declaration:name,fragment:formula});
  check("Admissibility includes all finite word conditions",norm(U.decl(foundation,"Admissible")).includes(norm("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)")));
  const normList=a=>"["+a.join(", ")+"]";
  const indexed=(name,length)=>"["+Array.from({length},(_,i)=>name+" "+i).join(", ")+"]";
  const block=(d,name)=>{const re=new RegExp("^  have "+name+"\\b","m"),m=re.exec(d);if(!m)throw Error("Missing local proof "+name);const rest=d.slice(m.index);const end=/\n  (?:have|exact|obtain|let)\b/.exec(rest);return end?rest.slice(0,end.index):rest.trimEnd();};
  for(const frame of I.frames){
    const name="frame_"+frame.name,d=U.decl(s,name),sig=U.signature(d,name),q=frame.prefix,m=q.length;
    check(name+": exact arbitrary width and admissible domain",sig.groups.some(x=>norm(x)==="(hq : Admissible L q)")&&sig.groups.some(x=>norm(x)==="(hL : "+frame.width+" ≤ L)")&&frame.width===m);
    check(name+": exact correlated input prefix",sig.groups.some(x=>norm(x)==="(hp : "+indexed("q",m)+" = "+normList(q)+")"));
    check(name+": exact caller argument scope",equal(sig.names,["q","L","hq","hL","hp"].concat(frame.filter?["hBack6"]:[])));
    if(frame.filter)check(name+": original actual back-six condition",sig.groups.some(x=>norm(x)==="(hBack6 : backCarry q L 6 = 0)"));
    check(name+": exact growth conclusion",sig.returnType.startsWith("carry q L = "+frame.grow+" ∧ nextWidth q L = "+(frame.grow?"L + 1":"L")));
    if(frame.next.length)check(name+": all fixed outputs in literal type",norm(sig.returnType).includes(indexed("nextColumns q L",frame.next.length)+" = "+normList(frame.next)));
    const expectedLocal=q.slice(0,frame.name==="F"?10:m).map((v,i)=>[i,v]);
    const local=[...d.matchAll(/have hp(\d+) : q (\d+) = (\d+) :=/g)].map(x=>[+x[1],+x[2],+x[3]]);
    check(name+": complete source projection inventory",equal(local,expectedLocal.map(([i,v])=>[i,i,v])));
    for(const [i,v] of expectedLocal){
      const b=block(d,"hp"+i);
      check(name+": actual list projection "+i,b.includes("congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hp")&&b.trimEnd().endsWith("exact he"),{index:i,coefficient:v});
    }
    const lows=[0];for(const v of q)lows.push(Math.floor((v+lows[lows.length-1])/10));
    const windows=[];
    for(const terminal of [0,1]){
      const backs=Array(m+1);backs[m]=terminal;
      for(let i=m-1;i>=0;i--)backs[i]=Math.floor((q[i]+backs[i+1])/10);
      if(frame.filter&&backs[frame.filter.index]!==frame.filter.value)continue;
      const outputs=q.map((v,i)=>frame.grow?(i===0?v+1-10*lows[1]:v+q[i-1]+lows[i]+backs[i]-10*(lows[i+1]+backs[i-1])):2*v+lows[i]+backs[i+1]-10*(lows[i+1]+backs[i]));
      check(name+": actual exterior carry follows prefix, boundary "+terminal,backs[0]===frame.grow,{terminal_back:terminal,exterior:backs[0]});
      for(let i=0;i<frame.next.length;i++)check(name+": independent folded balance "+i+", boundary "+terminal,outputs[i]===frame.next[i],{coefficient:q[i],low_in:lows[i],low_out:lows[i+1],back_in:backs[i],back_next:backs[i+1],output:outputs[i]});
      if(frame.free_output){
        const f=frame.free_output;
        check(name+": free reflected bit retained, boundary "+terminal,outputs[f.index]===f.constant+backs[f.back_index]&&outputs[f.index]<=f.upper,{back:backs[f.back_index],output:outputs[f.index]});
      }
      windows.push({terminal_back:terminal,low:lows,back:backs,outputs});
    }
    check(name+": complete binary boundary coverage is nonempty",windows.length>0,{tested_boundaries:[0,1],retained:windows.map(x=>x.terminal_back),qualification:"Necessary local windows only; arbitrary width, no global realization assertion."});
    if(!frame.filter)check(name+": both unseen boundary bits retained",windows.length===2);
    else check(name+": only stipulated actual condition filters boundary",windows.length===1&&windows[0].terminal_back===0);
    const lowAssertions=[...d.matchAll(/have hl(\d+) : carry q (\d+) = (\d+) :=/g)];
    for(const a of lowAssertions){
      const i=+a[1],value=+a[3],b=block(d,"hl"+i);
      check(name+": low recurrence value "+i,i===+a[2]&&lows[i]===value&&i<=m,{index:i,value});
      if(i===0)check(name+": low zero definitional",b.includes(":= rfl"));
      else check(name+": exact low recurrence proof "+i,norm(b).includes(norm("change (q "+(i-1)+" + carry q "+(i-1)+") / 10 = "+value))&&b.includes("rw [hp"+(i-1)+", hl"+(i-1)+"]")&&b.trimEnd().endsWith("rw [hp"+(i-1)+", hl"+(i-1)+"]"));
    }
    const backAssertions=[...d.matchAll(/have hb(\d+) : backCarry q L (\d+) = (\d+) :=/g)];
    for(const a of backAssertions){
      const i=+a[1],value=+a[3],b=block(d,"hb"+i);
      check(name+": reflected recurrence value "+i,i===+a[2]&&windows.every(w=>w.back[i]===value),{index:i,value});
      if(/back_high q/.test(b))check(name+": reflected high proof domain "+i,i<m&&q[i]>=10&&value===1&&b.includes("back_high q L "+i+" hq (by omega) (by omega)"));
      else if(/back_small q/.test(b))check(name+": reflected small proof domain "+i,i<m&&q[i]<=8&&value===0&&b.includes("back_small q L "+i+" hq (by omega) (by omega)"));
      else if(/back_step q/.test(b))check(name+": actual nine recurrence proof "+i,i<m&&q[i]===9&&b.includes("back_step q L "+i+" hq (by omega)")&&b.includes("rw [hp"+i+", hb"+(i+1)+"] at he")&&b.trimEnd().endsWith("exact he"));
      else if(frame.name==="F"&&i===6)check(name+": given back-six reused literally",b.includes(":= hBack6"));
      else if(frame.name==="F"&&i>=7)check(name+": stipulated nine interval propagates at "+i,q[i-1]===9&&b.includes("back_nine_step q L "+(i-1))&&b.includes("hb"+(i-1)));
      else throw Error(name+": unclassified reflected proof "+i);
    }
    check(name+": clock from actual back zero",norm(block(d,"hClock")).includes(norm("simpa only [backCarry, Nat.sub_zero] using hb0")));
    const widthBlock=block(d,"hWidth");
    check(name+": width matches actual clock",widthBlock.includes("unfold nextWidth")&&(frame.grow?widthBlock.includes("exact if_neg (by omega)"):widthBlock.includes("exact if_pos hClock")));
    if(frame.next.length)check(name+": complete admissibility transported",block(d,"hNext").includes("NormalizationBridge.admissible_next q L hq")&&block(d,"hNext").includes("rw [hWidth] at he")&&block(d,"hNext").trimEnd().endsWith("exact he"));
    const outputAssertions=[...d.matchAll(/have hy(\d+) : nextColumns q L (\d+) = (\d+) :=/g)];
    check(name+": every advertised fixed output has one source proof",equal(outputAssertions.map(x=>[+x[1],+x[2],+x[3]]),frame.next.map((v,i)=>[i,i,v])));
    for(const a of outputAssertions){
      const i=+a[1],value=+a[3],b=block(d,"hy"+i);
      if(frame.grow&&i===0)check(name+": exact growing exterior proof",b.includes("next_column_overflow_outer q L hq.1 hClock")&&(b.includes("rw [hp0, hl1] at he")||b.includes("rw [hl1, hp0] at he"))&&b.trimEnd().endsWith("omega"));
      else {
        check(name+": valid actual emission domain "+i,i<m&&(!frame.grow||i>0));
        const call=frame.grow?"growing_balance q L "+i+" hq (by omega) (by omega) hClock":"nongrowing_balance q L "+i+" hq (by omega) hClock";
        const eq=frame.grow?"change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(i-1)+") = q "+i+" + q "+(i-1)+" + carry q "+i+" + backCarry q L "+i+" at he":"change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+i+") = 2 * q "+i+" + carry q "+i+" + backCarry q L "+(i+1)+" at he";
        const rw=frame.grow?"rw [hp"+i+", hp"+(i-1)+", hl"+(i+1)+", hb"+(i-1)+", hl"+i+", hb"+i+"] at he":"rw [hp"+i+", hl"+(i+1)+", hb"+i+", hl"+i+", hb"+(i+1)+"] at he";
        check(name+": exact normalized emission equation "+i,b.includes(call)&&norm(b).includes(norm(eq))&&b.includes(rw)&&b.trimEnd().endsWith("omega"),{output:value});
      }
    }
    if(frame.free_output){
      const b=block(d,"hEdge");
      check(name+": exact affine edge proof",b.includes("nongrowing_balance q L 8 hq (by omega) hClock")&&norm(b).includes(norm("change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 8) = 2 * q 8 + carry q 8 + backCarry q L 9 at he"))&&b.includes("rw [hp8, hl9, hb8, hl8] at he")&&b.trimEnd().endsWith("omega"));
      check(name+": affine edge bound uses actual unassigned bit",block(d,"hBound").includes("back_bit q L 9 hq")&&!/have hb9/.test(d)&&sig.returnType.includes("nextColumns q L 8 = 3 + backCarry q L 9"));
    }
    trace.push({frame:frame.name,width_lower_bound:frame.width,prefix:q,growth:frame.grow,next_prefix:frame.next,windows});
  }

  const prefixes=Object.fromEntries(I.frames.map(f=>[f.name,f.prefix]));
  const p1=U.decl(s,I.endpoints[0].name),p2=U.decl(s,I.endpoints[1].name),sig1=U.signature(p1,I.endpoints[0].name),sig2=U.signature(p2,I.endpoints[1].name);
  const expectedReturns=[
    "let N := L + 1\nlet s := nextColumns q L\nlet t := nextColumns s N\nlet w := nextColumns t N\n"+
    ["carry q L = 1","nextWidth q L = N","Admissible N s","carry s N = 0","nextWidth s N = N","Admissible N t","carry t N = 0","nextWidth t N = N","Admissible N w","carry w N = 0","nextWidth w N = N",indexed("s",7)+" = "+normList(prefixes.S),indexed("t",6)+" = "+normList(prefixes.T),indexed("w",5)+" = "+normList(prefixes.W),"s 5 = 13","s 6 = 12"].join(" ∧ "),
    "let a := nextColumns f L\nlet e := nextColumns a (L + 1)\nlet d := nextColumns e (L + 2)\nlet u := nextColumns d (L + 3)\nlet r := nextColumns u (L + 3)\nlet q := nextColumns r (L + 3)\nlet s := nextColumns q (L + 3)\nlet t := nextColumns s (L + 4)\nlet w := nextColumns t (L + 4)\n"+
    ["carry f L = 1","carry a (L + 1) = 1","carry e (L + 2) = 1","carry d (L + 3) = 0","carry u (L + 3) = 0","carry r (L + 3) = 0","carry q (L + 3) = 1","iterPairs f L 7 = (L + 4, s)","Admissible (L + 4) s","carry s (L + 4) = 0","carry t (L + 4) = 0","carry w (L + 4) = 0","s 5 = 13","s 6 = 12",indexed("q",7)+" = "+normList(prefixes.Q),indexed("s",7)+" = "+normList(prefixes.S),indexed("t",6)+" = "+normList(prefixes.T),indexed("w",5)+" = "+normList(prefixes.W),"r 8 = 3 + backCarry u (L + 3) 9","r 8 ≤ 4"].join(" ∧ ")
  ];
  const signatures=[sig1,sig2];
  for(let j=0;j<I.endpoints.length;j++){
    const ep=I.endpoints[j],sig=signatures[j],md=meta.endpoints[j];
    check("Public "+ep.name+": exact arity and ordered arguments",equal(sig.names,ep.args)&&sig.names.length===[5,6][j]);
    check("Public "+ep.name+": complete independently specified return",norm(sig.returnType)===norm(expectedReturns[j]),{conjuncts:ep.fields});
    check("Public "+ep.name+": complete return field count",(sig.returnType.match(/∧/g)||[]).length+1===ep.fields);
    check("Public "+ep.name+": metadata exact full header",md.name===ep.name&&md.arity===ep.args.length&&equal(md.arguments,ep.args)&&md.header.trim()===sig.header.trim()&&md.return_type===sig.returnType);
    check("Public "+ep.name+": complete metadata binder groups",equal(md.binder_groups.map(x=>x.raw),sig.groups));
  }
  check("Public Q5: exact base domain",equal(sig1.groups.map(norm),["(q : Nat → Nat)","(L : Nat)","(hq : Admissible L q)","(hL : 7 ≤ L)","(hp : "+indexed("q",7)+" = "+normList(prefixes.Q)+")"]));
  check("Public F6: exact base domain",equal(sig2.groups.map(norm),["(f : Nat → Nat)","(L : Nat)","(hf : Admissible L f)","(hL : 13 ≤ L)","(hp : "+indexed("f",13)+" = "+normList(prefixes.F)+")","(hBack6 : backCarry f L 6 = 0)"]));
  const qCalls=[
    "frame_Q q L hq hL hp",
    "frame_S s (L + 1) hs (by omega) hSPrefix",
    "frame_T t (L + 1) ht (by omega) hTPrefix",
    "frame_W w (L + 1) hw (by omega) hWPrefix"
  ];
  for(const call of qCalls)check("Q5 exact actual frame call: "+call,p1.includes(call));
  check("Q5 SAME row lets",norm(p1.slice(sig1.end)).includes(norm("let s := nextColumns q L\nlet t := nextColumns s (L + 1)\nlet w := nextColumns t (L + 1)")));
  check("Q5 full result tuple",norm(p1).includes(norm("exact ⟨hqg, hwq, hs, hsng, hws, ht, htng, hwt, hw, hwng, hww, hSPrefix, hTPrefix, hWPrefix, hs5, hs6⟩")));
  check("Q5 both local forbidden coefficients are literal projections",p1.includes("congrArg (fun xs : List Nat => xs[5]?.getD 0) hSPrefix")&&p1.includes("congrArg (fun xs : List Nat => xs[6]?.getD 0) hSPrefix"));
  const fCalls=[
    "frame_F f L hf hL hp hBack6",
    "frame_A a (L + 1) hA (by omega) hAPrefix",
    "frame_E e (L + 2) hE (by omega) hEPrefix",
    "frame_D d (L + 3) hD (by omega) hDPrefix",
    "frame_U u (L + 3) hU (by omega) hUPrefix",
    "frame_R r (L + 3) hR (by omega) hRPrefix",
    "q_fourteen_prefix_forces_fifth_thirteen q (L + 3) hQ (by omega) hQPrefix"
  ];
  for(const call of fCalls)check("F6 exact actual frame call: "+call,p2.includes(call));
  const expectedLets=["let a := nextColumns f L","let e := nextColumns a (L + 1)","let d := nextColumns e (L + 2)","let u := nextColumns d (L + 3)","let r := nextColumns u (L + 3)","let q := nextColumns r (L + 3)","let s := nextColumns q (L + 3)","let t := nextColumns s (L + 4)","let w := nextColumns t (L + 4)"];
  check("F6 actual functions literally retained in proof",norm(p2.slice(sig2.end)).includes(norm(expectedLets.join("\n"))));
  const schedule=["F","A","E","D","U","R","Q","S","T","W"];let width=13;
  for(let j=0;j<schedule.length;j++){
    const f=I.frames.find(f=>f.name===schedule[j]);
    check("Chain width domain "+f.name,width>=f.width,{minimum_actual_width:width,required:f.width});
    if(j<schedule.length-1)check("Chain complete next prefix "+f.name+" to "+schedule[j+1],equal(f.next,I.frames.find(x=>x.name===schedule[j+1]).prefix));
    width+=f.grow;
    if(j===6)check("Chain SAME seventh width",width===17);
  }
  check("F6 typed numeral width aliases",p2.includes("have hwA : nextWidth a (L + 1) = L + 2 := hwA0")&&p2.includes("have hwE : nextWidth e (L + 2) = L + 3 := hwE0")&&p2.includes("have hwQ : nextWidth q (L + 3) = L + 4 := hwQ0"));
  check("F6 exact seven-step fold",norm(p2).includes(norm("have hSame : iterPairs f L 7 = (L + 4, s) := by\n    simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR, hwQ]")));
  check("F6 complete result assembled without reselecting any row",norm(p2).includes(norm("exact ⟨hFGrow, hAGrow, hEGrow, hDNg, hUNg, hRNg, hQGrow, hSame, hS, hSNg, hTNg, hWNg, hS5, hS6, hQPrefix, hSPrefix, hTPrefix, hWPrefix, hR8, hR8Bound⟩")));
  check("F6 Q5 destructuring preserves all sixteen fields",norm(p2).includes(norm("obtain ⟨hQGrow, hwQ0, hS, hSNg, _hwS, _hT, hTNg, _hwT, _hW, hWNg, _hwW, hSPrefix, hTPrefix, hWPrefix, hS5, hS6⟩")));
  const examples=I.endpoints.map((ep,j)=>signatures[j].header.replace("theorem "+ep.name,"example").trimEnd()+" := by\n  exact "+I.expected_module+"."+ep.name+" "+ep.args.join(" "));
  const expectedAudit="import "+I.expected_module+"\n\nset_option autoImplicit false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+examples.join("\n\n")+"\n\n"+I.endpoints.map(ep=>"#print axioms "+I.expected_module+"."+ep.name).join("\n")+"\n";
  check("Entire expanded imported audit equals both full literal declarations",audit===expectedAudit,H.textPin(expectedAudit));
  check("Both full argument applications and both axiom queries present",(audit.match(/^example\b/gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2);
  for(const [label,p] of [["source",packet.source],["audit",packet.audit]])check("Packet actual "+label+" owner",equal(p,I.pins[label]));
  check("Metadata complete current owners",equal(meta.source,I.pins.source)&&equal(meta.audit,I.pins.audit)&&meta.module===I.expected_module);
  check("Packet and metadata preserve source-only status",packet.status==="SOURCE_ONLY_UNCOMPILED"&&meta.status==="SOURCE_ONLY_UNCOMPILED");
  check("Packet author verdict not treated as peer",packet.author.checks===729&&packet.author.findings===14&&packet.author.independentReview==="pending");
  check("Packet original author history preserved",packet.history.git_blob==="8303af7e81154618c0d45e363799c6952fd8d77b");
  check("This checker has not loaded any author program into execution",Object.keys(I.bodies).every(k=>!["author_checker","builder","author_input","author_report"].includes(k)));
  findings.push(
    {id:"scope",text:"The new theorem is an arbitrary-width conditional finite-word result. It is not an actual196 occurrence, selected-frame, first-hit, or unconditional branch exclusion."},
    {id:"import",text:"The sole import is the held accepted P196.Foundations.LychrelDigitSums source. No unresolved Direct196Nongrowth.Foundation alias is used."},
    {id:"helpers",text:"Seven private carry/balance helpers are literal copies from repaired pre-center source 066e8fe4, whose substantive 1606/20 review is reused without replay."},
    {id:"independent-data",text:"The independent arithmetic uses the two possible terminal reflected bits for each fixed window. No author checker, producer, graph, old census or numeric-width search is executed."},
    {id:"boundary-scope",text:"The local windows are necessary carry equations, not global realizability claims. Allowing both terminal bits safely includes all arbitrary-width admissible inputs."},
    {id:"f-back6",text:"The sole special F premise is its actual reflected carry at6 equal to0. It propagates through the given nine coefficients, rather than assigning an independent tail bit."},
    {id:"frame-domains",text:"Every projected coefficient and balance index lies below the frame's explicit width lower bound; the positive-index growing equations use only interior indices."},
    {id:"frame-tail",text:"All constant backward states derive from high/small coefficients or the exact nine recurrence. No extra future coefficient or reflected-carry hypothesis is introduced."},
    {id:"u-free",text:"U reflected carry9 remains its actual unassigned binary value. The result preserves R8=3+that bit and R8≤4."},
    {id:"clocks",text:"F,A,E grow; D,U,R do not; Q grows. These actual clocks determine the same seventh S width L+4."},
    {id:"q14",text:"The separate full5 Q14 theorem uses the exact seven-entry prefix [11,2,7,16,17,14,16], distinct from the earlier Q15 cascade."},
    {id:"three-nongrowth",text:"The exact S,T,W prefixes force all three successive nongrowth clocks. W's fifth coefficient4 closes the backward carry through its initial four nines."},
    {id:"s-values",text:"S5=13 and S6=12 are both retained. S6 is needed in the next T5=8 computation."},
    {id:"same-functions",text:"Both public proofs compose the actual nextColumns functions and admissibility bridges. The full6 proof identifies literal iterPairs7 without replacing or reselecting a row."},
    {id:"audit",text:"Both full public statements, all5/6 ordered arguments, every result field and both qualified axiom queries are preserved in the complete literal imported audit."},
    {id:"metadata",text:"Current packet, source, audit and endpoint metadata pins agree. Author729/14 and its audit-parser history remain separate author evidence."},
    {id:"readiness",text:"The inspected source uses typed normalized indices, explicit lexical scopes, and closed numeral recurrence proofs. No concrete additional source blocker was found; this is not a Lean elaboration claim."},
    {id:"native",text:"No native compiler, kernel replay, imported-audit execution, provider-original acquisition, runtime/binary read, ref or admission action occurs in this review."}
  );
  return {
    schema:"p196-independent-back-zero-future-review-v1",status:"PASS_SOURCE_API_MATH_ONLY",
    source:I.pins.source,audit:I.pins.audit,module:I.expected_module,scope:{endpoints:2,argument_counts:[5,6],native:false,actual196_claim:false},
    summary:{checks:checks.length,findings:findings.length,frames:trace.length,binary_boundary_cases:trace.reduce((n,t)=>n+t.windows.length,0),old_review_reused_without_replay:"1606+20",payload_correction:false},
    input_bindings:I.pins,checks,findings,complete_local_carry_windows:trace,reviewer_history:I.reviewer_history
  };
};
