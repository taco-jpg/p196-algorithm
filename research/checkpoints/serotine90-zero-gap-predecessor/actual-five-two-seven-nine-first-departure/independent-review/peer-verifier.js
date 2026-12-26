function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}


function reviewFirstPhysicalDeparture(input) {
  const checks = [];
  const same = (x,y) => JSON.stringify(x) === JSON.stringify(y);
  function check(name, pass, detail) {
    checks.push({name, status: pass ? "PASS" : "FAIL", ...(detail === undefined ? {} : {detail})});
    if (!pass) throw new Error(name);
  }
  const id = s => ({bytes:utf8(s).length, computed_git_blob:gitBlob(s), sha256:sha256Text(s)});
  function matches(s,p) {
    const r=id(s);
    return r.computed_git_blob===(p.computed_git_blob||p.git_blob) &&
      (p.bytes===undefined||r.bytes===p.bytes) && (p.sha256===undefined||r.sha256===p.sha256);
  }
  function occurrence(s,x) { if(!x.length) return 0; return s.split(x).length-1; }
  function imports(s) { return [...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]); }
  function cutHeader(s,name) {
    const key="theorem "+name;
    const at=s.indexOf(key),end=s.indexOf(" := by",at);
    if(at<0||end<at||occurrence(s,key)!==1)throw Error("ambiguous theorem "+name);
    return s.slice(at,end);
  }
  function topSplit(s,separator) {
    let depth=0,start=0,out=[];
    for(let j=0;j<s.length;j++){
      if("([{".includes(s[j]))depth++;
      if(")]}".includes(s[j]))depth--;
      if(depth===0&&s.startsWith(separator,j)){
        out.push(s.slice(start,j).trim());start=j+separator.length;j+=separator.length-1;
      }
      if(depth<0)throw Error("negative delimiter depth");
    }
    if(depth!==0)throw Error("unbalanced delimiters");
    out.push(s.slice(start).trim());return out;
  }
  function beforeResult(h) {
    let depth=0;
    for(let j=0;j<h.length;j++){
      if("([{".includes(h[j]))depth++;
      else if(")]}".includes(h[j]))depth--;
      else if(h[j]===":"&&depth===0)return h.slice(0,j);
    }
    throw Error("missing result colon");
  }
  function args(h) { return [...beforeResult(h).matchAll(/\(([A-Za-z0-9_\s]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/)); }
  function exBody(s) {
    let depth=0;
    for(let j=0;j<s.length;j++){
      if("([{".includes(s[j]))depth++;
      else if(")]}".includes(s[j]))depth--;
      else if(s[j]===","&&depth===0)return s.slice(j+1).trim();
    }
    throw Error("missing existential body");
  }
  function transform(s,e) {
    if(!Number.isSafeInteger(e.position)||e.position<0||s.slice(e.position,e.position+e.before.length)!==e.before)throw Error("literal edit mismatch");
    return s.slice(0,e.position)+e.after+s.slice(e.position+e.before.length);
  }
  function readDeclaration(s,name,kind) {
    const marker=(kind||"theorem")+" "+name;
    const start=s.indexOf(marker);
    if(start<0)throw Error("missing declaration "+name);
    const tail=s.slice(start+marker.length);
    const next=/\n(?:private theorem|theorem|def|#print|end )\b/.exec(tail);
    return s.slice(start,next?start+marker.length+next.index:s.length).trim();
  }
  const selected=JSON.parse(input.selected_author.input_body);
  const old=JSON.parse(input.historical_author.input_body);
  const api=JSON.parse(selected.files["PublicAPI.json"]), types=JSON.parse(selected.files["FullTypes.json"]);
  const oldApi=JSON.parse(old.files["PublicAPI.json"]);
  const gm="P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture";
  const am="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture";
  const foundation="P196.Foundations.LychrelDigitSums";
  const old5279="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine";
  const old21134="P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine";
  const g=selected.sources[gm],a=selected.sources[am],f=selected.sources[foundation];
  const genericAudit=selected.files["ImportedGenericAudit.lean.txt"];
  const actualAudit=selected.files["ImportedActualAudit.lean.txt"];
  check("review is source-only",input.schema==="p196-first-physical-departure-independent-input-v1"&&selected.status==="SOURCE_ONLY_NATIVE_PENDING");
  check("no execution, search, acquisition, or ref write",same(selected.operations,{native:0,scalar_searches:0,provider_acquisitions:0,ref_writes:0}));
  check("known-byte hash fixtures",gitBlob("")==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"&&sha256Text("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
  for(const branch of ["historical_author","selected_author"]){
    for(const [field,pin] of Object.entries(input[branch].identities)){
      check(branch+" exact "+field,matches(input[branch][field],pin));
    }
    const parsed=JSON.parse(input[branch].input_body);
    const run=new Function(input[branch].verifier_body+";return verifyFirstPhysicalDeparture;")()(parsed);
    check(branch+" author reproduction",JSON.stringify(run,null,2)+"\n"===input[branch].checks_body,{checks:run.checks_passed});
  }
  check("generic source remains exactly reviewed",gitBlob(g)==="0fe57aee29e7423938d8b60a2af8adb9fea6de10"&&g===old.sources[gm]);
  check("actual source remains exactly reviewed",gitBlob(a)==="643057d6a4f06490c09a3438864e093ece3d9320"&&a===old.sources[am]);
  check("actual audit remains exact",gitBlob(actualAudit)==="c0b6869c7b534544376e0c0461f1c7b5f5585102"&&actualAudit===old.files["ImportedActualAudit.lean.txt"]);
  check("all public literal type bytes remain exact",selected.files["FullTypes.json"]===old.files["FullTypes.json"]);
  check("generic imported names are in scope",genericAudit.includes("open "+gm+"\n"));
  check("historical unresolved audit is rejected",!old.files["ImportedGenericAudit.lean.txt"].includes("open "+gm+"\n")&&["NineCorridorState","NineCorridorColumn","FirstDepartureProfile"].every(n=>old.files["ImportedGenericAudit.lean.txt"].includes(n)));
  check("audit correction is precisely one namespace open",genericAudit===old.files["ImportedGenericAudit.lean.txt"].replace("open DecimalDigits FoldedDecimal\n","open DecimalDigits FoldedDecimal\nopen "+gm+"\n"));
  check("all selected peer locators are exact-length Git names",Object.values(api.source_peers).every(x=>/^[0-9a-f]{40}$/.test(x)));
  check("historical malformed peer is rejected",oldApi.source_peers.nine_cut_generic==="67359da42ad8260f2e6c7fa1a62b5ca8eb65c699a0"&&!/^[0-9a-f]{40}$/.test(oldApi.source_peers.nine_cut_generic));
  check("corrected exact-nine generic peer",api.source_peers.nine_cut_generic==="359da42ad8260f2e6c7fa1a62b5ca8eb65c699a0");
  check("full24 plus full9 interface",api.fresh_modules===2&&api.full_endpoints===2&&api.total_explicit_arguments===33&&same(api.endpoints.map(r=>r.arity),[24,9]));
  check("source-only authority boundary",api.runtime_admission===null&&selected.closure.runtime_admission===null&&api.native_executions===0&&api.caller_premises_added===0);
  for(const e of api.endpoints){
    const src=selected.sources[e.module],h=cutHeader(src,e.theorem_name);
    const audit=e.role==="generic"?genericAudit:actualAudit;
    const actualArgs=args(h),t=types.endpoints.find(x=>x.module===e.module);
    check(e.role+" complete source and audit identities",matches(src,e.source)&&matches(audit,e.audit));
    check(e.role+" complete source, API, and type header",h===e.full_header&&t.full_header===h&&src.includes(h+" := by"));
    check(e.role+" exact full result",h.slice(h.indexOf(" :\n")+3)===e.full_result&&t.full_result===e.full_result);
    check(e.role+" every explicit argument",same(actualArgs,e.explicit_arguments)&&same(actualArgs,t.explicit_arguments)&&actualArgs.length===e.arity);
    check(e.role+" complete imported statement",e.full_example_header===h.replace("theorem "+e.theorem_name,"example")&&occurrence(audit,e.full_example_header+" := by")===1);
    check(e.role+" exact theorem application",audit.includes("exact "+e.endpoint+" "+actualArgs.join(" ")));
    check(e.role+" one public declaration and axiom print",[...src.matchAll(/^theorem /gm)].length===1&&occurrence(src,"#print axioms "+e.theorem_name)===1);
    check(e.role+" no proof escape",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b|#eval|run_meta|Classical\.choose|canonical_exists/m.test(src));
    check(e.role+" finite unchanged source limits",src.includes("set_option maxRecDepth 100000")&&src.includes("set_option maxHeartbeats 4000000")&&!src.includes("set_option maxHeartbeats 0"));
  }
  check("only three public support definitions",same(Object.keys(api.full_support_definitions),["NineCorridorState","NineCorridorColumn","FirstDepartureProfile"]));
  for(const [name,body]of Object.entries(api.full_support_definitions)){
    check("complete transparent "+name,body===readDeclaration(g,name,"def")+"\n"&&body===types.full_support_definitions[name]);
  }
  const inv=selected.inverse;
  check("eight complete file pairs",inv.files.length===8&&new Set(inv.files.map(x=>x.path)).size===8);
  check("every complete pair starts from absence",inv.files.every(x=>x.before===""));
  let fileStages=0;
  for(const row of inv.files){
    check("raw pair identity "+row.path,matches(row.before,row.before_identity)&&matches(row.after,row.after_identity)&&selected.files[row.path]===row.after);
    let state=row.before;
    for(const e of row.stages){state=transform(state,e);fileStages++;}
    check("forward literal source "+row.path,state===row.after);
    for(const e of row.inverse)state=transform(state,e);
    check("inverse literal source "+row.path,state===row.before);
  }
  check("creation stage count is explicit",fileStages===inv.summary.whole_file_stages);
  const cl=selected.closure;
  check("complete source-derived import graph",cl.rows.length===15&&cl.ordered.length===15&&same(JSON.parse(selected.files["ImportClosure.json"]),cl));
  check("selected source identity set has15 unique modules",Object.keys(selected.sources).length===15&&new Set(cl.rows.map(x=>x.module)).size===15);
  const visited=new Set(),active=new Set(),order=[];
  function walk(m){if(m==="Std"||visited.has(m))return;if(active.has(m)||!selected.sources[m])throw Error("missing/cyclic import "+m);active.add(m);for(const dep of imports(selected.sources[m]))walk(dep);active.delete(m);visited.add(m);order.push(m);}
  cl.roots.forEach(walk);
  check("topological order comes from actual imports",same(order,cl.ordered)&&same(cl.roots,[gm,am]));
  for(const row of cl.rows){
    check("import identity "+row.module,matches(selected.sources[row.module],row)&&same(imports(selected.sources[row.module]),row.imports));
  }
  check("generic Foundation-only",same(imports(g),[foundation])&&gitBlob(f)==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("actual imports only two exact-nine suppliers and new generic",same(imports(a),[old5279,old21134,gm]));
  check("all unchanged dependency bodies stay literal",Object.entries(old.sources).every(([n,b])=>selected.sources[n]===b));
  check("selected679145 dependency and its old public interface remain explicit",cl.effective_dependency_replacement.selected_source==="679145c7099c9b240474804fc64104377522ada9"&&cl.effective_dependency_replacement.historical_source==="15e214da28e9a557f919cde2f104b6cb99f9d033"&&cl.effective_dependency_replacement.unchanged_public_type===true);

  const genericHeader=cutHeader(g,"growing_nine_corridor_first_departure");
  const actualHeader=cutHeader(a,"actual196_five_two_seven_nine_first_departure");
  const parent5279Header=cutHeader(selected.sources[old5279],"actual196_five_two_seven_nine_fifth_exact_nine");
  const parent21134Header=cutHeader(selected.sources[old21134],"actual196_two_eleven_three_four_high_cut_fifth_exact_nine");
  const p5279=parent5279Header.slice(parent5279Header.indexOf("    ∃"));
  const p21134=parent21134Header.slice(parent21134Header.indexOf("    ∃"));
  check("actual caller adds no premise",beforeResult(actualHeader).replace(/^theorem \S+/,"")===beforeResult(parent5279Header).replace(/^theorem \S+/,""));
  check("generic caller has exact physical finite joins",["(hvq : ∀ j, j < W → nextColumns v V j = q j)","(hqp : ∀ j, j < W → nextColumns q W j = p j)","(hpd : ∀ j, j < W → nextColumns p W j = d j)"].every(x=>genericHeader.includes(x)));
  check("generic three admissible inputs and G/NG/NG clocks",["(hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)","(hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)","(hWidth : V+1 = W)"].every(x=>genericHeader.includes(x)));
  check("generic starting width is precisely5",genericHeader.includes("(hV : 5 ≤ V)")&&!beforeResult(genericHeader).includes("6 ≤ V"));
  check("complete original5279 nineteen facts",topSplit(exBody(p5279),"∧").length===19&&actualHeader.includes(p5279));
  check("complete original21134 thirty-eight facts",topSplit(exBody(p21134),"∧").length===38);
  const expected21134=p21134.replace(/\bd\b/g,"p").replace(/\bL\b/g,"W").replace(/\bk\b/g,"(k-1)").replaceAll("((k-1)-1)","(k-2)").replaceAll("((k-1)-2)","(k-3)");
  check("literal same-history substitution preserves38 facts",actualHeader.includes(expected21134));
  const hc=inv.header_correspondences;
  check("old5279 header has no transformation",hc.original5279_return.before===p5279&&hc.original5279_return.after===p5279);
  check("five full-header substitutions have exact endpoints",hc.same21134_return.stages.length===5&&hc.same21134_return.before===p21134&&hc.same21134_return.after===expected21134);
  let hstate=p21134;
  for(const step of hc.same21134_return.stages){
    check("header entry "+step.label,hstate===step.before);
    for(const edit of step.edits.slice().sort((a,b)=>b.position-a.position))hstate=transform(hstate,edit);
    check("header result "+step.label,hstate===step.after);
  }
  check("header full forward",hstate===expected21134);
  for(const step of hc.same21134_return.inverse){if(hstate!==step.before)throw Error("header reverse mismatch");hstate=step.after;}
  check("header full inverse",hstate===p21134);
  const tail=a.slice(a.lastIndexOf("  exact ⟨")+9),returned=tail.slice(0,tail.indexOf("⟩")).split(",").map(s=>s.trim());
  const outer=["p","e","f","hp","hpa","hW12","hk18","hpNG","hpWidth","hpd","hpHead","hpLow","hpHigh","he","hf","hp4","hpLow5","hpHigh5","hOldCases","heZero","hfOne","hdNine"];
  const older=["q","v","V","a","b","c","h","hW8","hk9","hqcanActual","hvcanActual","hqAdm","hvAdm","hVQ","hQL","hvQ","hqp","hvq","hclock","hqHead","hqLow","hqHigh","ha","hb","hc","hh","hvHead","hvLow","hvHigh","hW9","hk11","hq4","hv3","hv4","hvLow4","hvLow5","hvHigh4","hvHigh5","hqLow5","hFifthTarget","hW12Again","hk17","hQHigh5Zero","hpExactNine","hpLow5Zero"];
  const fresh=["i","hi5","hiV","hiNine","hState","hEarlier","hProfile","hiRoom","hiBeforeMiddle"];
  check("all76 return constructor components are the retained bindings",same(returned,[...outer,...older,...fresh])&&returned.length===76);
  check("all65 facts and11 existential fields are explicit",api.retention.total_retained_facts===57&&api.retention.total_actual_facts===65&&returned.length-65===11);
  check("immediate predecessor is supplied by one exact call",occurrence(a,old5279+".actual196_five_two_seven_nine_fifth_exact_nine")===1&&a.includes("k d W hd hW h0 h1 h2 h3"));
  check("older SAME tuple is supplied at actual predecessor time",occurrence(a,old21134+".actual196_two_eleven_three_four_high_cut_fifth_exact_nine")===1&&a.includes("(k-1) p W hp (by omega) hp0 hp1 hp2 hp3 hpHigh4"));
  check("stored clock is preserved before destructuring",a.includes("have hClockCopy := hclock\n  rcases hClockCopy with ⟨_, _, _, hvG, hqNG, _⟩"));
  const clock=selected.sources["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"];
  check("clock decomposition matches the exact definition",clock.includes("4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0 ∧"));
  check("canonical transports use only exact Nat predecessor equalities",a.includes("have hQTime : (k-1)-1 = k-2 := by omega")&&a.includes("have hVTime : (k-1)-2 = k-3 := by omega")&&a.includes("simpa only [hQTime] using hqcan")&&a.includes("simpa only [hVTime] using hvcan"));
  check("no canonical witness replacement",!/canonical_exists|Classical\.choose|choose\s+\w+/.test(a));
  check("generic called on exact v/q/p/d paired rows",a.includes("(columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W) V W\n      hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd"));
  check("starting ports use same retained facts",a.includes("(by omega) hv4 hvLow5 hvHigh5 hqLow5 hQHigh5Zero hpLow5Zero hpHigh5One")&&a.includes("hpHigh5.trans hfOne"));
  check("physical state contains all seven ports",api.full_support_definitions.NineCorridorState.includes("v (i-1) = 9 ∧\n  carry v i = 0 ∧ carry v (V-i) = 1 ∧\n  carry q i = 1 ∧ carry q (W-i) = 0 ∧\n  carry p i = 0 ∧ carry p (W-i) = 1"));
  check("every prior column retains four values and both exact states",api.full_support_definitions.NineCorridorColumn.includes("v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧\n  NineCorridorState v q p V W i ∧\n  NineCorridorState v q p V W (i+1)"));
  check("profile uses actual reflected alpha beta gamma",["let α := carry q (W-(i+1))","let β := carry p (W-(i+1))","let γ := carry v (V-(i+1))"].every(x=>api.full_support_definitions.FirstDepartureProfile.includes(x)));
  check("all three bits are bounded in the profile",api.full_support_definitions.FirstDepartureProfile.includes("α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1"));
  const grow=readDeclaration(g,"growing_after_nine","theorem");
  check("delayed digit comes from previous physical column",grow.includes("folded_delay_update v V (i-1) hiPrevious hv.2.2.2.1")&&grow.includes("V-1-(i-1) = V-i")&&grow.includes("rw [hPreviousNext, hPreviousReflect, hPrevious, hHigh] at h"));
  check("growing emission has current low0 and delayed high0",grow.includes("have hDelay : extended v V (V-i) = 0")&&grow.includes("folded_emission_overflow v V i hiV hvG")&&grow.includes("simpa only [hLow, hDelay, Nat.add_zero] using hj.symm.trans h"));
  for(const [name,ports]of [
    ["folded_carry_transition",["carry q (i + 1) = (q i + carry q i) / 10","carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"]],
    ["folded_delay_update",["extended q L (L - (i + 1))","(q i + carry q (L - 1 - i)) % 10"]],
    ["folded_emission_overflow",["(q i + carry q i) % 10 + extended q L (L - i)"]],
    ["next_column_no_overflow",["nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i))","2 * q i + carry q i + carry q (L - 1 - i)"]],
    ["carry_bounded",["∀ i, i ≤ L → carry q i ≤ 1"]]
  ]){
    const body=readDeclaration(f,name);
    check("actual Foundation law "+name,ports.every(x=>body.includes(x)));
  }
  const nine=readDeclaration(g,"nine_column","theorem"),departure=readDeclaration(g,"departure_column","theorem");
  check("all scalar helpers require finite physical index room",[grow,nine,departure].every(s=>s.includes("(hiV : i < V)")));
  check("zero low and one reflected carry propagate through each9",["hVLNext : carry v (i+1) = 0","hVHNext : carry v (V-(i+1)) = 1","hQLNext : carry q (i+1) = 1","hQHNext : carry q (W-(i+1)) = 0","hPLNext : carry p (i+1) = 0","hPHNext : carry p (W-(i+1)) = 1"].every(x=>nine.includes(x)));
  check("nine transition preserves incoming state",nine.includes("have hStateOriginal := hState")&&nine.includes("hDNine, hStateOriginal,\n    hNextPrevious, hVLNext, hVHNext, hQLNext, hQHNext, hPLNext, hPHNext"));
  check("physical next reflected indices are normalized",nine.includes("V-1-i = V-(i+1)")&&nine.includes("W-1-i = W-(i+1)")&&departure.includes("V-1-i = V-(i+1)")&&departure.includes("W-1-i = W-(i+1)"));
  check("departure derives10 before modulo reduction",departure.indexOf("have hVTen : 10 ≤ v i")<departure.indexOf("have hQValue : q i + 10 = v i")&&departure.includes("have hVBound := hv.2.2.1 i hiV"));
  check("actual p high cut drives the lower14 bound",departure.includes("rw [hPH, hWR] at hPHigh")&&departure.includes("have hPNine : 9 ≤ p i := by omega")&&departure.includes("have hVFourteen : 14 ≤ v i := by omega"));
  check("full linear conservation equations remain literal",["q i + 10 = v i","p i + 19 = 2*v i + carry q (W-(i+1))","d i + 10*(carry p (i+1)+1) = 2*p i + carry p (W-(i+1))"].every(x=>departure.includes(x)));
  check("five oldest-value branches exhaust14 through18",departure.includes("v i = 14 ∨ v i = 15 ∨ v i = 16 ∨ v i = 17 ∨ v i = 18")&&departure.includes("rcases hValues with h14 | h15 | h16 | h17 | h18"));
  check("v14 is split only at the actual alpha bit",departure.includes("have hQBit : carry q (W-(i+1)) = 0 ∨ carry q (W-(i+1)) = 1")&&departure.includes("rcases hQBit with hZero | hOne"));
  check("generic existence uses bounded constructive induction",g.includes("have hPrefix : ∀ n, 5+n ≤ V")&&g.includes("induction n with")&&!/\bclassical\b|Nat\.find|Classical\./.test(g));
  check("prefix induction retains every earlier complete column",g.includes("by_cases hjOld : j < 5+n")&&g.includes("exact hEarlier j hj5 hjOld")&&g.includes("have hjEq : j = 5+n")&&g.includes("exact hColumn"));
  check("earliest non9 branch retains its exact physical state",g.includes("exact ⟨5+n, by omega, by omega, hNine, hState, hEarlier⟩"));
  check("induction reaches actual terminal carry",g.includes("have hEnd := hPrefix (V-5) (by omega)")&&g.includes("have hEndIndex : 5+(V-5) = V := by omega")&&g.includes("have hTerminalZero : carry v V = 0 := hAll.1.2.1"));
  check("generic width5 endpoint needs no extra age or central assumption",!beforeResult(genericHeader).includes("Canonical")&&!beforeResult(genericHeader).includes("2*i")&&!beforeResult(genericHeader).includes("i+4"));
  check("actual symmetry reflects v3 at V-4",a.includes("have hMirrorIndex : V-1-(V-4) = 3")&&a.includes("hvAdm.2.2.2.1 (V-4) hNearIndex")&&a.includes("rw [hMirrorIndex, hv3] at hSym"));
  check("V-4 comparison covers earlier/equal/later cases",a.includes("by_cases hEarly : i < V-4")&&a.includes("by_cases hStrict : V-4 < i")&&a.includes("(hEarlier (V-4) (by omega) hStrict).1")&&a.includes("have hFourteen : 14 ≤ columnSum v V i := hProfile.1"));
  check("half-width proof compares the same physical carry",a.includes("have hLow : carry (columnSum v V) i = 0 := hState.2.1")&&a.includes("have hHigh : carry (columnSum v V) (V-i) = 1 := hState.2.2.1"));
  check("reflected earlier state is an existing prefix state",a.includes("(hEarlier (V-i) hReflectedFirst hReflectedEarlier).2.2.2.2.1")&&a.includes("hReflectedState.2.1"));
  check("both room bounds are conclusions rather than premises",actualHeader.endsWith("i+4 < V ∧ 2*i < V")&&!beforeResult(actualHeader).includes("i :"));
  check("exact nine-state arithmetic identities",9%10===9&&(9+1)%10===0&&Math.floor(9/10)===0&&Math.floor(10/10)===1);
  check("non9 lower-bound certificate",2*(13-10)+1+1===8&&8<9);
  const affineRows=[
    {v:15,q:5,p0:11,d0:2},
    {v:16,q:6,p0:13,d0:6},
    {v:17,q:7,p0:15,d0:10},
    {v:18,q:8,p0:17,d0:14}
  ];
  for(const r of affineRows){
    check("symbolic affine identity at v="+r.v,r.q===r.v-10&&r.p0===2*r.v-19&&r.d0===2*r.p0-20&&r.p0>=10&&r.p0+1<=18,{coefficient_of_alpha_in_p:1,coefficient_of_alpha_in_d:2,coefficient_of_beta_in_d:1});
  }
  check("v14 alpha0 forces beta1 and permits d9",2*14-19===9&&Math.floor(9/10)===0&&Math.floor((9+0)/10)===0&&Math.floor((9+1)/10)===1&&2*9+1-10===9);
  check("v14 alpha1 gives p10 and d=beta",2*14-19+1===10&&Math.floor(10/10)===1&&2*10-20===0);
  check("actual alpha/beta are never replaced by independent witnesses",!genericHeader.includes("∃ α")&&!genericHeader.includes("∃ β")&&!actualHeader.includes("∃ α")&&!actualHeader.includes("∃ β"));
  check("least v departure is not asserted as least d departure",api.scope.first_target_departure===false&&api.scope.global_exclusion===false&&api.scope.independent_realizability_claim===false);
  check("no new scalar enumeration",selected.operations.scalar_searches===0&&api.scalar_searches===0);

  const selectedIndex=JSON.parse(input.selected_author.index_body);
  const oldIndex=JSON.parse(input.historical_author.index_body);
  const selectedMap={
    generic:"ZeroGapGrowingNineCorridorFirstDeparture.lean.txt",
    actual:"ZeroGapActualFiveTwoSevenNineFirstDeparture.lean.txt",
    public_api:"PublicAPI.json",
    full_types:"FullTypes.json",
    generic_full_audit:"ImportedGenericAudit.lean.txt",
    actual_full_audit:"ImportedActualAudit.lean.txt",
    closure:"ImportClosure.json",
    notes:"Notes.md"
  };
  for(const [name,path]of Object.entries(selectedMap))check("selected index binds complete "+name,matches(selected.files[path],selectedIndex.selection[name]));
  check("corrected generic audit and API pins",gitBlob(genericAudit)==="e197e44ec02683a17002f60510ad311ee27cd937"&&gitBlob(selected.files["PublicAPI.json"])==="f093ae87207cd13b3fad3d713a871d9bd18f231d");
  check("complete corrected inverse raw identity",gitBlob(JSON.stringify(selected.inverse,null,2)+"\n")==="a79556400217ba8675a3b9b8dab5801496aead2a");
  check("only audit and API file bodies changed",same(Object.keys(selected.files).filter(k=>selected.files[k]!==old.files[k]),["ImportedGenericAudit.lean.txt","PublicAPI.json"]));
  const added=[];
  for(const row of inv.files){
    const previous=old.inverse.files.find(r=>r.path===row.path);
    check("all earlier inverse stages retained "+row.path,same(row.stages.slice(0,previous.stages.length),previous.stages));
    const next=row.stages.slice(previous.stages.length);
    if(next.length)added.push({path:row.path,stages:next});
  }
  check("three correction stages exactly",added.length===2&&added[0].path==="ImportedGenericAudit.lean.txt"&&added[0].stages.length===1&&added[1].path==="PublicAPI.json"&&added[1].stages.length===2&&fileStages===14);
  const onlyMetadata=JSON.parse(JSON.stringify(oldApi));
  onlyMetadata.endpoints[0].audit=api.endpoints[0].audit;
  onlyMetadata.source_peers.nine_cut_generic="359da42ad8260f2e6c7fa1a62b5ca8eb65c699a0";
  check("API changes only the audit identity and malformed peer locator",same(onlyMetadata,api));
  check("all support definitions and both full headers are unchanged",same(api.full_support_definitions,oldApi.full_support_definitions)&&api.endpoints.every((r,j)=>r.full_header===oldApi.endpoints[j].full_header&&r.full_result===oldApi.endpoints[j].full_result));
  check("authenticated corrected supplier peer",gitBlob(selected.confirmed_generic_peer)==="359da42ad8260f2e6c7fa1a62b5ca8eb65c699a0"&&JSON.parse(selected.confirmed_generic_peer).source==="6f88809f4c761d124fe950c89da05fae7a67d188"&&JSON.parse(selected.confirmed_generic_peer).independent_checks===67);
  check("closed correction remains explicit history",selectedIndex.corrections.historical_index==="e9da3a7f1fc18653f46c6bd69088d489d76887e5"&&selectedIndex.corrections.historical_generic_audit==="3530253b95a283a9a9f30c7dddd853e8ff273b56"&&selectedIndex.corrections.historical_api==="7d7ba0b6bf41c828cbbe455adb99b1bc09184bd7"&&selectedIndex.corrections.source_bytes_unchanged===true);
  check("no independent theorem-acceptance claim",selectedIndex.runtime_admission===null&&selectedIndex.operations.native_executions===0&&selectedIndex.scope.global_exclusion_claim===false);
  const failed=checks.filter(x=>x.status!=="PASS");
  return {
    schema:"p196-first-physical-departure-independent-result-v1",
    status:"PASS_SOURCE_REVIEW_NATIVE_PENDING",
    checks_passed:checks.length,
    failed_checks:failed,
    checks,
    selection:{
      generic:gitBlob(g),actual:gitBlob(a),api:gitBlob(selected.files["PublicAPI.json"]),
      types:gitBlob(selected.files["FullTypes.json"]),generic_audit:gitBlob(genericAudit),
      actual_audit:gitBlob(actualAudit),author_index:gitBlob(input.selected_author.index_body)
    },
    scope:{
      fresh_modules:2,full_endpoints:2,arities:[24,9],explicit_arguments:33,
      exact_dependency_modules:15,complete_file_pairs:8,whole_file_stages:14,
      full_header_stages:5,retained_parent_facts:[19,38],new_actual_facts:8,
      total_actual_facts:65,return_constructor_components:76,
      first_physical_v_break_from_index:5,
      possible_first_v_values:[14,15,16,17,18],
      actual_derived_room:["i+4 < V","2*i < V"],
      first_d_departure_claim:false,independent_realizability_claim:false,
      global_exclusion_claim:false
    },
    corrected_findings:[
      {kind:"imported-audit namespace",old:"3530253b95a283a9a9f30c7dddd853e8ff273b56",selected:gitBlob(genericAudit),proof_sources_changed:false},
      {kind:"malformed supplier locator",old:"67359da42ad8260f2e6c7fa1a62b5ca8eb65c699a0",selected:"359da42ad8260f2e6c7fa1a62b5ca8eb65c699a0",proof_sources_changed:false}
    ],
    author_reproduction:{historical_checks:156,selected_checks:161,raw_results_exact:true},
    mathematical_review:{
      finite_existence:"The unchanged physical carry terminal rules out an all-nine suffix through V.",
      scalar_scope:"Six fixed affine identities for the displayed alternatives; no coefficient or orbit search.",
      actual_transport:"All prior canonical witnesses, clocks, widths, joins and57 facts remain attached to supplied d.",
      midpoint_scope:"The actual v3 reflection and the SAME low/reflected carry give both strict bounds."
    },
    operations:{lean_or_python_execution:0,new_scalar_searches:0,provider_or_archive_acquisitions:0,ref_writes:0},
    qualification:"Independent source/API/statement/inverse review and pure-JS checks. No Lean compilation or kernel acceptance is asserted for either new source."
  };
}
