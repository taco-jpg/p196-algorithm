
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


const FINITE_FINDINGS=[
  "The separate conditional envelope is authenticated at150607 bytes and SHA25622eea418a3e3f0ebd7acecf44689cb6965ab6dc1ebedad782e75df5075fbcfee. All eighteen supplied prefix/profile combinations are retained.",
  "Each H word is realized by Foundation's exact decimal convention: low half max(q-9,0), high half min(q,9), and half the even center. Digits, leading positivity and all original column sums are checked.",
  "Five reverse-and-add steps use arbitrary-precision BigInt with quotient/remainder reversal, independently cross-checked by decimal-string reversal.",
  "All ninety numeric steps and all 108 stored H/G/F/A/E/D words agree in every position, including complete widths, output digits and carries.",
  "All histories have overflow sequence 00111. H and G are nongrowing; F, A and E are growing. No clock or carry is relabeled.",
  "The three prefix quadruples are exactly the r=6 rows of the retained TwoRank table, and occur in the earlier Clock00111 and Refined tables. Complete exact source bodies are retained.",
  "Every D begins [1,7,15,11,6,14]. These finite prefix facts do not establish occurrence in the orbit of 196.",
  "All210 stored path cells match actual carry arrays in order H-low,H-back,G-low,G-back,F-low,F-back.",
  "Reflected carry at i is c[L-i], whereas reflection of a coefficient uses L-1-i. Every stored end state, path junction and central carry collision respects that distinction.",
  "The path coefficients reflect to the complete H/G/F words. Every stored reachable/validity flag is checked against its realized witness.",
  "Each prefix group realizes all six G profiles, including all four low and four reflected carries from the unchanged public nine-argument contract.",
  "The SAME v is retained across every stage. F(v..v+2)=(7,9,10), A(v+1)=17, A(v+2)=0, with F low carries001 and reflected carries011.",
  "All eighteen also have F5 in {6,15}, v>=6 and v+8<F. This is numeric compatibility with the Seventh/room facts, not a new theorem.",
  "All eighteen models satisfy the SAME A(v)=11 as well as A(v+1)=17 and A(v+2)=0. No model is discarded to obtain this result.",
  "The preceding F coefficient is4 in eight models and13 in ten. Each equals4+9*carry F v, and the actual reflected carry at v-1 equals carry F v.",
  "OlderIncomingForks also retains older canonical witnesses at t-6 and beyond. This H-through-D dataset does not certify those full older conclusions or any actual orbit time.",
  "No SAME selected-Q certificate is supplied or transferred to an earlier time. The models do not discharge that additional actual-history condition.",
  "The reported64 states,1216 edges, candidate counts, path-count totals and minimal-width claims remain historical calculation metadata; this review does not re-enumerate them.",
  "No Lean/native process, provider-original acquisition or ref mutation occurred. The classifier source's failed original is not promoted to acceptance.",
  "The portable checker runs as CommonJS using only Node's standard filesystem module for optional CLI I/O. The two recorded executions here use cloud functions JavaScript while the host is offline.",
  "Every model has v=8. Six H widths are22 and twelve are24; the two nongrowing steps preserve that width, followed by three successive width increases. Every F5 is6.",
  "The earlier base18 report remains unchanged and separate. Its absence of A(v)=11 did not establish impossibility; the present supplied histories explicitly realize that extra finite condition."
];

function numericFiniteReview(models) {
  const checks = [], histories = [];
  function check(id, pass, evidence) {
    const row = {id, passed: !!pass};
    if (evidence !== undefined) row.evidence = evidence;
    checks.push(row);
  }
  function same(a,b) { return JSON.stringify(a) === JSON.stringify(b); }
  function digits(n) { return n.toString().split("").reverse().map(Number); }
  function columns(ds) { return ds.map((d,i) => d+ds[ds.length-1-i]); }
  function carries(q) {
    const c=[0];
    for(let i=0;i<q.length;i++) c.push(Math.floor((q[i]+c[i])/10));
    return c;
  }
  function reverse(n) {
    let r=0n;
    for(let z=n;z>0n;z/=10n) r=10n*r+z%10n;
    return r;
  }
  function value(ds) {
    let n=0n;
    for(let i=ds.length-1;i>=0;i--) n=10n*n+BigInt(ds[i]);
    return n;
  }
  function realize(q) {
    const L=q.length;
    return q.map((x,i) => i<L-1-i ? Math.max(0,x-9) : L-1-i<i ? Math.min(x,9) : x/2);
  }
  const labels=["H","G","F","A","E","D"];
  const profiles=[
    {q:[3,9,15],low:[0,0,0,1],back:[0,1,1,0]},
    {q:[3,14,14],low:[0,0,1,1],back:[0,1,1,1]},
    {q:[13,14,4],low:[0,1,1,0],back:[1,1,0,1]},
    {q:[3,4,15],low:[1,0,0,1],back:[0,0,1,0]},
    {q:[13,4,5],low:[1,1,0,0],back:[1,0,0,0]},
    {q:[13,9,4],low:[1,1,1,0],back:[1,0,0,1]}
  ];
  check("model-count",models.length===18,models.length);
  for(let index=0;index<models.length;index++) {
    const model=models[index], id="model/"+index, v=model.v;
    check(id+"/integer-v",Number.isSafeInteger(v)&&v>=0,v);
    for(const label of labels) {
      const q=model.rows[label], L=q.length;
      check(id+"/"+label+"/positive-width",L>0,L);
      check(id+"/"+label+"/coefficient-range",q.every(x=>Number.isInteger(x)&&x>=0&&x<=18));
      check(id+"/"+label+"/positive-outer",q[0]>0,q[0]);
      check(id+"/"+label+"/whole-symmetry",q.every((x,i)=>x===q[L-1-i]));
      check(id+"/"+label+"/center-even",L%2===0||q[(L-1)/2]%2===0);
    }
    const ds=realize(model.rows.H);
    check(id+"/H/realized-bounded-digits",ds.every(x=>Number.isInteger(x)&&x>=0&&x<=9));
    check(id+"/H/nonzero-lead",ds[ds.length-1]>0);
    check(id+"/H/realized-all-columns",same(columns(ds),model.rows.H));
    let n=value(ds);
    const states=[], clock=[];
    for(let j=0;j<labels.length;j++) {
      const label=labels[j], d=digits(n), q=columns(d), c=carries(q), L=d.length;
      check(id+"/"+label+"/numeric-width",L===model.rows[label].length,{actual:L,stored:model.rows[label].length});
      check(id+"/"+label+"/numeric-whole-row",same(q,model.rows[label]));
      check(id+"/"+label+"/canonical-value",n>0n&&value(d)===n&&d[L-1]>0);
      check(id+"/"+label+"/carry-all-binary",c.every(x=>x===0||x===1));
      if(model.carries&&model.carries[label]) check(id+"/"+label+"/stored-whole-carry",same(c,model.carries[label]));
      const state={label,width:L,integer:n.toString(),digits_least_significant_first:d,columns:q,carry:c};
      states.push(state);
      if(j+1<labels.length) {
        const reversed=reverse(n), sum=n+reversed, out=q.map((x,i)=>(x+c[i])%10);
        if(c[L]!==0) out.push(c[L]);
        check(id+"/"+label+"/decimal-reversal-independent",reversed===BigInt(n.toString().split("").reverse().join("")));
        check(id+"/"+label+"/numeric-step-word-value",sum===value(q));
        check(id+"/"+label+"/numeric-step-output-digits",same(digits(sum),out));
        check(id+"/"+label+"/width-transition",digits(sum).length===L+c[L]);
        clock.push(c[L]);state.reversed_integer=reversed.toString();state.successor_integer=sum.toString();
        n=sum;
      }
    }
    check(id+"/clock-00111",same(clock,[0,0,1,1,1]),clock);
    const at=Object.fromEntries(states.map(x=>[x.label,x]));
    const F=at.F,G=at.G,A=at.A,D=at.D;
    check(id+"/same-v-interior-F",v+2<F.width,{v,F:F.width});
    check(id+"/same-v-interior-A",v+2<A.width,{v,A:A.width});
    check(id+"/nongrowing-G-F-width",G.width===F.width);
    check(id+"/core-A-seventeen-zero",A.columns[v+1]===17&&A.columns[v+2]===0,A.columns.slice(v,v+3));
    check(id+"/F-seven-nine-ten",same(F.columns.slice(v,v+3),[7,9,10]),F.columns.slice(v,v+3));
    check(id+"/F-low-carries",same(F.carry.slice(v+1,v+4),[0,0,1]),F.carry.slice(v+1,v+4));
    const fback=[0,1,2].map(k=>F.carry[F.width-(v+k)]);
    check(id+"/F-reflected-carries",same(fback,[0,1,1]),fback);
    const gactual={q:G.columns.slice(v,v+3),low:G.carry.slice(v,v+4),back:[0,1,2,3].map(k=>G.carry[G.width-(v+k)])};
    const matches=profiles.flatMap((p,i)=>same(p,gactual)?[i]:[]);
    check(id+"/exact-six-profile-match",matches.length===1,{actual:gactual,matches});
    check(id+"/current-D-prefix",same(D.columns.slice(0,6),[1,7,15,11,6,14]),D.columns.slice(0,6));
    const aEleven=A.columns[v]===11;
    if(aEleven&&v>0) {
      check(id+"/conditional-eleven-F-preceding-value",F.columns[v-1]===4+9*F.carry[v],{previous:F.columns[v-1],carry:F.carry[v]});
      check(id+"/conditional-eleven-F-preceding-back",F.carry[F.width-(v-1)]===F.carry[v]);
    }
    histories.push({
      input_index:index,input_locator:model.locator,retained_prefix:model.retained_prefix??null,
      same_v:v,clock,G_profile_index:matches.length===1?matches[0]:null,
      A_at_v:A.columns[v],A_at_v_is_eleven:aEleven,
      F_previous:v>0?F.columns[v-1]:null,F_room_margin:F.width-(v+2),
      states
    });
  }
  return {
    schema:"p196-finite-history-independent-numeric-review-v1",
    status:checks.every(x=>x.passed)?"PASS":"FAIL",
    checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,
    model_count:models.length,checks,histories,
    A_v_eleven_count:histories.filter(x=>x.A_at_v_is_eleven).length,
    qualification:"Exactly the supplied 18 finite histories are checked. These computations do not establish occurrence in the orbit of 196 or Lean certification."
  };
}

function checkStoredPaths(P, base) {
  const checks=[];
  function ck(id,passed,evidence){const r={id,passed:!!passed};if(evidence!==undefined)r.evidence=evidence;checks.push(r);}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  ck("exploration/schema",P.schema==="p196-two-nongrowth-conditional-eleven-finite-models-v1");
  ck("exploration/three-prefix-groups",P.results.length===3&&P.accepted_r6_prefix_count===3);
  ck("exploration/author-status-unformalized",P.status==="COMPUTATIONAL_EVIDENCE_CONDITIONAL_ELEVEN_LEAN_PENDING");
  ck("exploration/no-native-or-ref",P.native===0&&P.provider_originals===0&&P.refs===0);
  const expectedTriples=[[3,4,15],[3,14,14],[13,4,5],[13,14,4],[3,9,15],[13,9,4]];
  const modelSummary=[];
  let serial=0;
  for(let group=0;group<P.results.length;group++) {
    const R=P.results[group], prefix=R.prefix;
    ck("group/"+group+"/six-targets",R.targets.length===6);
    ck("group/"+group+"/six-target-order",same(R.targets.map(t=>t.G_columns),expectedTriples));
    const realizedIndices=[];
    for(let targetIndex=0;targetIndex<R.targets.length;targetIndex++,serial++) {
      const T=R.targets[targetIndex], W=T.witness, N=base.histories[serial], id="path/"+group+"/"+targetIndex;
      const S=Object.fromEntries(N.states.map(x=>[x.label,x]));
      const L=S.H.width,v=W.v;
      realizedIndices.push(N.G_profile_index);
      ck(id+"/same-v",v===N.same_v);
      ck(id+"/stored-width",W.width===L,W.width);
      ck(id+"/stored-clocks",same(W.clocks,N.clock));
      ck(id+"/stored-current-prefix",same(W.current_prefix,S.D.columns.slice(0,6)));
      ck(id+"/exact-target-triple",same(T.G_columns,S.G.columns.slice(v,v+3)));
      ck(id+"/record-reachable-with-witness",T.reachable===true);
      for(const name of ["H","G","F","A"]) ck(id+"/retained-prefix/"+name,same(prefix[name],S[name].columns.slice(0,prefix[name].length)),prefix[name]);
      ck(id+"/path-half-width",T.path.length*2===L,{path_length:T.path.length,width:L});
      function state(k){return ["H","G","F"].flatMap(name=>[S[name].carry[k],S[name].carry[L-k]]);}
      ck(id+"/initial-state",same(T.path[0].start,P.initial_state)&&same(state(0),P.initial_state),state(0));
      for(let j=0;j<T.path.length;j++) {
        const X=T.path[j], qid=id+"/cell/"+j;
        for(const label of ["H","G","F"]) ck(qid+"/stored-coefficient/"+label,X[label]===S[label].columns[j]);
        ck(qid+"/whole-start-state",same(X.start,state(j)),{stored:X.start,actual:state(j)});
        ck(qid+"/whole-end-state",same(X.end,state(j+1)),{stored:X.end,actual:state(j+1)});
        if(j>0)ck(qid+"/path-connected",same(T.path[j-1].end,X.start));
        for(const [label,offset] of [["H",0],["G",2],["F",4]]) {
          ck(qid+"/low-index-equation/"+label,X.end[offset]===Math.floor((X[label]+X.start[offset])/10));
          ck(qid+"/reflected-index-equation/"+label,X.start[offset+1]===Math.floor((X[label]+X.end[offset+1])/10));
        }
        ck(qid+"/H-to-G-emission",X.G===(X.H+X.start[0])%10+(X.H+X.end[1])%10);
        ck(qid+"/G-to-F-emission",X.F===(X.G+X.start[2])%10+(X.G+X.end[3])%10);
      }
      const last=T.path[T.path.length-1].end;
      ck(id+"/center-boundary-collisions",last[0]===last[1]&&last[2]===last[3]&&last[4]===last[5],last);
      for(const label of ["H","G","F"]) {
        const left=T.path.map(x=>x[label]);
        ck(id+"/whole-path-reconstruction/"+label,same(left.concat(left.slice().reverse()),S[label].columns));
      }
      const computedValidity={
        current_six_matches:same(S.D.columns.slice(0,6),[1,7,15,11,6,14]),
        all_five_clock_matches:same(N.clock,[0,0,1,1,1]),
        conditional_A_v_eleven:S.A.columns[v]===11,
        seventh_F5:S.F.columns[5],
        fixed_HGF_prefix_matches:["H","G","F"].every(name=>same(prefix[name],S[name].columns.slice(0,5)))
      };
      ck(id+"/all-stored-validity-fields",same(T.validity,computedValidity),{stored:T.validity,computed:computedValidity});
      ck(id+"/retained-Seventh-F5",S.F.columns[5]===6||S.F.columns[5]===15,S.F.columns[5]);
      ck(id+"/unconditional-lower-room",6<=v);
      ck(id+"/unconditional-reflected-room",v+8<S.F.width);
      modelSummary.push({group,target:targetIndex,G_triple:T.G_columns,profile_index:N.G_profile_index,width_H:L,v,
        H_integer:S.H.integer,D_integer:S.D.integer,A_v:S.A.columns[v],F5:S.F.columns[5],
        path_cells:T.path.length,all_stored_path_states_match:true});
    }
    ck("group/"+group+"/every-full-six-profile-present",same(realizedIndices.slice().sort((a,b)=>a-b),[0,1,2,3,4,5]));
  }
  const A_v_distribution={};
  for(const x of modelSummary)A_v_distribution[x.A_v]=(A_v_distribution[x.A_v]||0)+1;
  return {checks,modelSummary,A_v_distribution,
    path_cells:modelSummary.reduce((s,x)=>s+x.path_cells,0),
    scope_exclusions:["No enumeration of all 64 states or 1216 claimed graph edges.",
      "No verification of candidate_count, path-count totals, minimal width, or reachability completeness.",
      "No assertion of membership in the orbit of 196, and no Lean/native execution.",
      "All supplied models satisfy A(v)=11, but earlier canonical predecessors, selected-Q history and actual196 occurrence remain outside this dataset."]};
}

function reviewFiniteHistories(I) {
  const meta=[];
  function ck(id,passed,evidence){const x={id,passed:!!passed};if(evidence!==undefined)x.evidence=evidence;meta.push(x);}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function pin(s){const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}
  function bind(name,record,expected){
    const p=pin(record.content);
    ck("input/"+name+"/bytes",p.bytes===record.bytes);
    ck("input/"+name+"/sha256",p.sha256===record.sha256);
    ck("input/"+name+"/git",p.git_blob===record.git_blob&&p.git_blob===expected);
    return record.content;
  }
  ck("input/schema",I.schema==="p196-complete-conditional18-review-inputs-v1");
  const P=JSON.parse(bind("exploration",I.exploration,"b1f5d17f0afd938c487603aaf0e247a989be6f25"));
  const F=bind("Foundation",I.foundation,"8a865176625283648a8a20dd2411ed77670eb0a2");
  const contract=bind("contract",I.six_profile_contract,"8365a45421f3f4a6541142c290f9c481a202d458");
  const API=JSON.parse(bind("API",I.accepted_API_context,"49a4afb2e63baefb1e68e118941dce631f2a2a9d"));
  const defs=[
    "def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
    "def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)",
    "def step (n : Nat) : Nat := n + reverse10 n",
    "def realizingDigit (q : Nat → Nat) (L i : Nat) : Nat :=\n  if i < L - 1 - i then q i - 9\n  else if L - 1 - i < i then min (q i) 9\n  else q i / 2",
    "def columnSum (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d i + reflected d L i",
    "def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d (L - 1 - i)",
    "def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"
  ];
  defs.forEach((d,i)=>ck("Foundation/definition/"+i,F.includes(d),d));
  const ids={Clock00111:"6ef506f17de70f5ffeff5000da511cf162af5dab",Refined:"189daf141f224356e97cf95be9a36e58fbf307a3",OlderForks:"d067bee0694afb3281454df90e9d1fd12998c798",TwoRank:"8cf6490d54ae995a1fa09c303dc949511e426189"};
  for(const [k,id] of Object.entries(ids)){
    const d=API.sources[k],p=pin(d.source);
    ck("API/"+k+"/source",p.bytes===d.bytes&&p.sha256===d.sha256&&p.git_blob===d.git_blob&&p.git_blob===id,p);
  }
  const older=API.sources.OlderForks.source;
  const start=older.indexOf("theorem actual196_older_incoming_forks\n");
  const oh=older.slice(start,older.indexOf(" := by",start));
  ck("authority/owner",P.inherited_prefix_authority.carrier===API.sources.OlderForks.owner&&API.sources.OlderForks.owner==="98c6166493cf90d3bf9b4cc801612fe01043f5fd");
  ck("authority/source-hash",P.inherited_prefix_authority.source_sha256===API.sources.OlderForks.sha256);
  ck("authority/clock-00111",oh.includes("[0,0,1,1,1]"));
  ck("authority/two-rank-membership",oh.includes("∈ ActualElevenTwoRankRefinedClock00111.retainedQuadruples"));
  ck("authority/older-witness-outside-model",oh.includes("∃ (j : Nat → Nat) (J : Nat)")&&oh.includes("orbit 196 (t-6)"));
  function table(s){
    const line=s.split("\n").find(x=>x.startsWith("def retainedQuadruples :"));
    if(!line)throw new Error("Missing literal retainedQuadruples");
    return JSON.parse(line.slice(line.indexOf(":=")+2).trim().replace(/\(/g,"[").replace(/\)/g,"]"));
  }
  const tables={};
  for(const k of ["Clock00111","Refined","TwoRank"]){
    tables[k]=table(API.sources[k].source);
    ck("table/"+k+"/shape",tables[k].every(row=>row.length===4&&row.every(w=>w.length===5&&w.every(Number.isInteger))));
  }
  const prefixes=P.results.map(r=>["A","F","G","H"].map(k=>r.prefix[k]));
  const selected=tables.TwoRank.filter(row=>same(row[0],[9,16,11,9,13]));
  ck("table/exact-r6-prefixes",same(selected,prefixes),selected);
  prefixes.forEach((p,i)=>{
    for(const k of ["Clock00111","Refined","TwoRank"])ck("prefix/"+i+"/in-"+k,tables[k].some(q=>same(p,q)));
    ck("prefix/"+i+"/literal-H-fork",oh.includes("= ["+P.results[i].prefix.H.join(",")+"]"));
    ck("prefix/"+i+"/F3-five",p[1][3]===5);
    ck("prefix/"+i+"/F1-F2-fork",(p[1][1]===7&&p[1][2]===4)||(p[1][1]===16&&p[1][2]===13));
  });
  const cs=contract.indexOf("theorem nongrowing_spatial_seven_nine_ten_predecessors\n");
  const ch=contract.slice(cs,contract.indexOf(" := by",cs));
  const arrays=Array.from(ch.matchAll(/=\s*\[([0-9,]+)\]/g),m=>m[1].split(",").map(Number));
  ck("contract/eighteen-literal-arrays",arrays.length===18);
  const rows=Array.from({length:6},(_,i)=>({q:arrays[3*i],low:arrays[3*i+1],back:arrays[3*i+2]}));
  const models=[];
  P.results.forEach((R,i)=>R.targets.forEach((T,j)=>models.push({
    locator:"results["+i+"].targets["+j+"].witness",v:T.witness.v,retained_prefix:R.prefix,
    rows:Object.fromEntries(["H","G","F","A","E","D"].map(k=>[k,T.witness[k]]))
  })));
  const numeric=numericFiniteReview(models),paths=checkStoredPaths(P,numeric);
  numeric.histories.forEach(h=>{
    const g=h.states.find(s=>s.label==="G"),v=h.same_v;
    const actual={q:g.columns.slice(v,v+3),low:g.carry.slice(v,v+4),back:[0,1,2,3].map(k=>g.carry[g.width-v-k])};
    ck("contract/model/"+h.input_index,h.G_profile_index!==null&&same(rows[h.G_profile_index],actual));
  });
  ck("conditional/all18-A-v-eleven",numeric.A_v_eleven_count===18,numeric.A_v_eleven_count);
  numeric.histories.forEach(h=>{
    const f=h.states.find(s=>s.label==="F"),a=h.states.find(s=>s.label==="A"),v=h.same_v;
    ck("conditional/model/"+h.input_index+"/A-triple",same(a.columns.slice(v,v+3),[11,17,0]));
    ck("conditional/model/"+h.input_index+"/observed-v8",v===8,v);
    ck("conditional/model/"+h.input_index+"/observed-width",h.states[0].width===22||h.states[0].width===24,h.states[0].width);
    ck("conditional/model/"+h.input_index+"/F-preceding-family",f.columns[v-1]===4||f.columns[v-1]===13,f.columns[v-1]);
    ck("conditional/model/"+h.input_index+"/F-preceding-correlated-carry",f.columns[v-1]===4+9*f.carry[v]&&f.carry[f.width-(v-1)]===f.carry[v]);
    ck("conditional/model/"+h.input_index+"/Seventh-F5-six",f.columns[5]===6);
  });
  const checks=[...meta,...numeric.checks,...paths.checks];
  return {
    schema:"p196-independent-conditional18-complete-review-v1",
    status:checks.every(c=>c.passed)?"PASS_COMPUTATIONAL_EVIDENCE_ONLY":"FAIL",
    checks_passed:checks.filter(c=>c.passed).length,checks_failed:checks.filter(c=>!c.passed).length,
    findings_count:FINITE_FINDINGS.length,findings:FINITE_FINDINGS,
    inputs:Object.fromEntries(["exploration","foundation","six_profile_contract","accepted_API_context"].map(k=>[k,pin(I[k].content)])),
    exact_carry_state_order:["carry H i","carry H (L-i)","carry G i","carry G (L-i)","carry F i","carry F (L-i)"],
    prefix_authority:{record:P.inherited_prefix_authority,source_pins:Object.fromEntries(Object.entries(API.sources).map(([k,v])=>[k,pin(v.source)])),literal_r6_prefixes:selected,complete_OlderForks_header:oh,
      qualification:"Exact source identities and literal tables checked; accepted status is retained from existing records, without fresh original/native admission review."},
    model_count:18,numeric_steps:90,full_words:108,path_cells:paths.path_cells,A_v_distribution:paths.A_v_distribution,
    conditional_A_v_eleven_count:numeric.A_v_eleven_count,
    F_previous_distribution:numeric.histories.reduce((a,h)=>(a[h.F_previous]=(a[h.F_previous]||0)+1,a),{}),
    compact_model_table:paths.modelSummary,checks,histories:numeric.histories,exclusions:paths.scope_exclusions,
    execution:{engine:"cloud functions JavaScript",host_status:"offline",Lean_native:0,provider_original_acquisitions:0,ref_actions:0,model_search:0}
  };
}
if(typeof module!=="undefined"&&typeof require==="function"){
  module.exports={reviewFiniteHistories};
  if(require.main===module){
    const fs=require("node:fs");
    if(process.argv.length!==4)throw new Error("Usage: node review_conditional_histories.cjs INPUTS.json REVIEW.json");
    const r=reviewFiniteHistories(JSON.parse(fs.readFileSync(process.argv[2],"utf8")));
    fs.writeFileSync(process.argv[3],JSON.stringify(r,null,2)+"\n","utf8");
    if(r.checks_failed)process.exitCode=1;
  }
}
