function sha256Utf8(str) {
 const bytes=[];
 for(const ch of str){const n=ch.codePointAt(0);if(n<128)bytes.push(n);else if(n<2048)bytes.push(192|(n>>6),128|(n&63));else if(n<65536)bytes.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else bytes.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}
 const bits=bytes.length*8;bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(let s=24;s>=0;s-=8)bytes.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)bytes.push((lo>>>s)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const r=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let p=0;p<bytes.length;p+=64){
  const w=new Uint32Array(64);for(let i=0;i<16;i++)w[i]=(bytes[p+4*i]<<24)|(bytes[p+4*i+1]<<16)|(bytes[p+4*i+2]<<8)|bytes[p+4*i+3];
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(r(a,7)^r(a,18)^(a>>>3))+w[i-7]+(r(b,17)^r(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const s1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+s1+ch+K[i]+w[i])>>>0,s0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
  const v=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
 }
 return H.map(n=>n.toString(16).padStart(8,"0")).join("");
}

function createLinkedChecker() {
  "use strict";

  // SOURCE ONLY: no invocation is authorized by this file.
  // All observations are arbitrary Nat values. Decimal strings and BigInt
  // preserve exact arithmetic beyond Number.MAX_SAFE_INTEGER.
  const PINS = Object.freeze({
    linkedSourceBlob: "c8a21826ed7d5e4493c9a2654bc31bd4ad0da251",
    linkedSourceSha256: "3ad46cd5357c7301366812bf6b9cdbda65712368bc6bf4c856c625614a26316f",
    oldBodySourceBlob: "992ad5107d8445dfcfe784dfb566fa8ccc1912ef",
    oldBodySourceSha256: "ea00fb3fdc35a647371be68124338c591de604f899a90432a8f425f25e410746",
    gapSourceBlob: "9041b8889b8b95ec76db0ca441e84a6fbe4bfdf9",
    gapSourceSha256: "d16b12cb69614fbf5a4b417818d5204817028fba5883ebaa88128c43f495a2f4"
  });

  const PAIRS = [];
  for (let v = 0; v < 19; ++v) {
    for (let k = 0; k < 2; ++k) PAIRS.push(Object.freeze({ v, k }));
  }
  Object.freeze(PAIRS);

  function nat(x) {
    if (typeof x === "bigint" && x >= 0n) return x;
    if (typeof x === "number" && Number.isSafeInteger(x) && x >= 0) {
      return BigInt(x);
    }
    if (typeof x === "string" && /^(0|[1-9][0-9]*)$/.test(x)) {
      return BigInt(x);
    }
    throw new TypeError("Expected a nonnegative exact integer or canonical decimal Nat string");
  }

  function vector(x, length, label) {
    if (!Array.isArray(x) || x.length !== length) {
      throw new TypeError(label + " must contain exactly " + length + " entries");
    }
    return Array.from(x, nat);
  }

  function ports(input) {
    if (input === null || typeof input !== "object") {
      throw new TypeError("Expected {a:[6 Nats], l:[5 Nats], h:[5 Nats]}");
    }
    return {
      a: vector(input.a, 6, "a"),
      l: vector(input.l, 5, "l"),
      h: vector(input.h, 5, "h")
    };
  }

  function small(x, bound) {
    return typeof x === "number" && Number.isInteger(x) && 0 <= x && x < bound;
  }

  function pairBound(p) {
    return p !== null && typeof p === "object" && small(p.v, 19) && small(p.k, 2);
  }

  function quotient(p) { return Math.floor((p.v + p.k) / 10); }
  function residue(p) { return (p.v + p.k) % 10; }

  function inInterval(left, right) {
    const r = residue(left);
    return r <= right.v && right.v <= r + 9;
  }

  function oddValue(p, high) {
    return residue(p) + Number((BigInt(p.v) + high) % 10n);
  }

  function evenValue(a, low, predecessor, high) {
    return Number((a + low) % 10n) +
      Number((BigInt(predecessor.v) + high) % 10n);
  }

  function oddGuards(v1, v2, v3) {
    if (10 <= v1 && v1 <= 14 && v2 === 2 * (v1 - 10) &&
        !(2 * (v1 - 10) + 1 <= v3)) return false;
    if (4 <= v1 && v1 <= 8 && v2 === 2 * v1 + 2 &&
        !(v3 <= 2 * v1 + 1)) return false;
    return true;
  }

  function gapGuard(v0, v1, v2, v3, k1) {
    const a = v0 < 9 ? v0 : v0 - 9;
    const b = Math.max(0, v1 - a);
    if (!(1 <= a && 6 <= b && b <= 9 &&
          10 <= v1 && v1 <= 13 && k1 === 0)) return true;
    return v2 + Math.max(0, 2 * b - 10) <= v3 && v3 <= v2 + 10;
  }

  // Literal translation of all sixteen old WitnessBody conjuncts.
  // No observed middle-odd equation is added.
  function oldBody(a, low, high, p) {
    if (p.length !== 5 || !p.every(pairBound)) return false;
    for (let i = 0; i < 5; ++i) {
      if (low[i] !== BigInt(quotient(p[i]))) return false;
    }
    for (const i of [0, 2, 4]) {
      if (a[i + 1] !== BigInt(evenValue(a[i], low[i], p[i], high[i]))) {
        return false;
      }
    }
    return inInterval(p[0], p[1]) &&
      p[2].v === oddValue(p[1], high[1]) &&
      inInterval(p[2], p[3]) &&
      p[4].v === oddValue(p[3], high[3]) &&
      oddGuards(p[1].v, p[2].v, p[3].v);
  }

  // These scan the SAME complete set of 38 bounded pairs.
  function evenPairs(a, next, low, high) {
    return PAIRS.filter(p =>
      low === BigInt(quotient(p)) &&
      next === BigInt(evenValue(a, low, p, high)));
  }

  function oddPairs(low, high, next, before) {
    return PAIRS.filter(p =>
      low === BigInt(quotient(p)) &&
      next === oddValue(p, high) &&
      inInterval(before, p));
  }

  function lowPairs(low, before) {
    return PAIRS.filter(p =>
      low === BigInt(quotient(p)) && inInterval(before, p));
  }

  function witnessShape(w) {
    return w !== null && typeof w === "object" &&
      Array.isArray(w.v) && w.v.length === 6 && Array.from(w.v).every(x => small(x, 19)) &&
      Array.isArray(w.k) && w.k.length === 5 && Array.from(w.k).every(x => small(x, 2)) &&
      Array.isArray(w.n) && w.n.length === 5 && Array.from(w.n).every(x => small(x, 19)) &&
      Array.isArray(w.j) && w.j.length === 5 && Array.from(w.j).every(x => small(x, 2));
  }

  // Full predicate check, independent of the pruning order.
  function linkedBody(input, w) {
    if (!witnessShape(w)) return false;
    const v = w.k.map((k, i) => ({ v: w.v[i], k }));
    const n = w.j.map((k, i) => ({ v: w.n[i], k }));
    if (!oldBody(input.a, input.l, input.h, v)) return false;
    if (!gapGuard(w.v[0], w.v[1], w.v[2], w.v[3], w.k[1])) return false;
    // Use the full H, not H mod 10, before taking this quotient.
    const linkedHigh = v.map((p, i) => (BigInt(p.v) + input.h[i]) / 10n);
    if (!oldBody(w.v.map(x => BigInt(x)), w.k.map(x => BigInt(x)), linkedHigh, n)) return false;
    return gapGuard(w.n[0], w.n[1], w.n[2], w.n[3], w.j[1]);
  }

  function verifyWitness(input, witness) {
    return linkedBody(ports(input), witness);
  }

  function* enumerate(input) {
    const x = ports(input);
    // Necessary consequences of the bounded witnesses, not extra premises.
    if (x.l.some(v => v > 1n) ||
        [1, 3, 5].some(i => x.a[i] > 18n)) return;

    const v0s = evenPairs(x.a[0], x.a[1], x.l[0], x.h[0]);
    const v2s = evenPairs(x.a[2], x.a[3], x.l[2], x.h[2]);
    const v4s = evenPairs(x.a[4], x.a[5], x.l[4], x.h[4]);

    for (const p0 of v0s) {
      for (const p2 of v2s) {
        for (const p1 of oddPairs(x.l[1], x.h[1], p2.v, p0)) {
          for (const p4 of v4s) {
            for (const p3 of oddPairs(x.l[3], x.h[3], p4.v, p2)) {
              const outer = [p0, p1, p2, p3, p4];
              if (!oldBody(x.a, x.l, x.h, outer) ||
                  !gapGuard(p0.v, p1.v, p2.v, p3.v, p1.k)) continue;

              const v = outer.map(p => p.v);
              const k = outer.map(p => p.k);
              const g = outer.map((p, i) => (BigInt(p.v) + x.h[i]) / 10n);
              const n0s = evenPairs(BigInt(v[0]), BigInt(v[1]), BigInt(k[0]), g[0]);
              const n2s = evenPairs(BigInt(v[2]), BigInt(v[3]), BigInt(k[2]), g[2]);

              for (const q0 of n0s) {
                for (const q2 of n2s) {
                  for (const q1 of oddPairs(BigInt(k[1]), g[1], q2.v, q0)) {
                    for (const q3 of lowPairs(BigInt(k[3]), q2)) {
                      if (!oddGuards(q1.v, q2.v, q3.v) ||
                          !gapGuard(q0.v, q1.v, q2.v, q3.v, q1.k)) continue;
                      const n4 = oddValue(q3, g[3]);
                      // n4 is forced; only its binary inlet remains free.
                      for (let j4 = 0; j4 < 2; ++j4) {
                        const q4 = { v: n4, k: j4 };
                        if (BigInt(quotient(q4)) !== BigInt(k[4])) continue;
                        // v5 is forced by the final even inner equation.
                        const v5 = residue(p4) + Number((BigInt(n4) + g[4]) % 10n);
                        const w = {
                          v: [...v, v5],
                          k: k.slice(),
                          n: [q0.v, q1.v, q2.v, q3.v, n4],
                          j: [q0.k, q1.k, q2.k, q3.k, j4]
                        };
                        if (linkedBody(x, w)) yield w;
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }

  function findFirst(input) {
    for (const witness of enumerate(input)) {
      return {
        status: "SUPPORTED_WITH_EXACT_WITNESS",
        supported: true,
        witness,
        exhaustedAllBranches: false,
        mathematicalStatus: "COMPUTATIONAL_ONLY_PENDING_LEAN"
      };
    }
    return {
      status: "UNSUPPORTED_AFTER_COMPLETE_FINITE_SEARCH",
      supported: false,
      witness: null,
      exhaustedAllBranches: true,
      mathematicalStatus: "COMPUTATIONAL_ONLY_PENDING_LEAN"
    };
  }

  return Object.freeze({ pins: PINS, enumerate, findFirst, verifyWitness });
}

function savedTenthLinkedSixFilterModule() {
"use strict";
// Source-only preparation bound to the one actual returned tenth result.
// This factory and every checker/query/control remain uninvoked.
const PARENT = {"blob":"2f4cc704c7c9cc81e29abc9b5843a05d8aaf7c63","sha256":"7c0cef96e4e99f37129e5cea39028bc174af3f96b2ba932a27a9ef511cb346aa","bytes":619729,"nodes":2946,"edges":5491};
const INPUTS = [["172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f","97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",9570],["642a5de5fa93045b2b7ec841391702f179562c58","ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",1412837],["2b479fb08a7697e187d5b0a71955f0be1bd7ab6e","bfa9b0b65af0c054f824f5de7b348bb1f5949059e3c1833719b818191fb4f647",679615],["e995dff877f8c4c6074ba3030758bfd49302cbe0","d2620845217ec9111a0fb95ca5fa7759fc15005e88e55f00908764055e392fd1",384813],["749a6f1783e562b0767369e6525e1386cc59146a","dccdfb92cd763047e0733fde16ef8caf56e755d185e9eeae5378d9430f8e6920",480699],["9aa2d749216a53908b3b2e452b7b8ebae33adde0","203cee02881776001a202135fa23020dfbff754c16134aa84c5a2aa97d0b4eb6",532624]];
const CHECKER = ["5481302f71567e38bb5c535013c41906cf7df062","66ea6ba1bb1c7c0294f9b430fc89e0a9d6e3024e1fc6837f663be31fec4a0bd1",8455];
const SOURCES = [
 ["P196.UniformSixRelaxationProbe.SharedPredecessorSixLinked","3ad46cd5357c7301366812bf6b9cdbda65712368bc6bf4c856c625614a26316f",14112,4,"1353957913edfc20109d37ed044e3e3eea2676f55b453635b223a26bf2d8dec0"],
 ["P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch","fa757880ce55d6d21b33ca68d8045e1708e207fbf2520a02e8a430db5e7bfbcb",10635,3,"51a8291e5a3348d62f8a85c0067b356b2eebdc51a99cfa232223b7635beae18f"],
 ["P196.UniformSixRelaxationProbe.FiniteLinkedMaskProjection","96b2d92ebd42f462522ea475e6c85e5f5942dfeb3cb4b20ffffb48f8b2c8fb38",3718,4,"f8d0bfc641070cf5eb4044d62694a3d0aa3c683a865dde9f693ccf7313d795b9"]
];
const LIMIT={nodes:65536,edges:262144,distinct_tuples:1805,overall_ms:55000,result_bytes:16777216};
const COL=["w","z","x"],U=[2,4,8,16,14,10];
const need=(b,m)=>{if(!b)throw Error(m);};
const nat=x=>Number.isSafeInteger(x)&&x>=0;
const bytes=s=>unescape(encodeURIComponent(s)).length;
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
let consumed=false;

function mapSixthInputs(rawBase,rawSix,rawParent){
const raw=[rawBase,rawSix,rawParent];raw.forEach((s,i)=>need(typeof s==="string"&&bytes(s)===INPUTS[i][2]&&sha256Utf8(s)===INPUTS[i][1],"immutable input "+i));
const [input,six,parent]=raw.map(JSON.parse),g=parent.graph,rows=input.rows,five=six.graph.five_row_nodes;
need(input.schema==="p196-saved-scc-history-input-v1"&&input.node_count===159&&input.edge_count===421&&same(input.clock,U),"base identity");
need(six.schema==="p196-saved-six-row-support-lift-v1"&&six.lifted_five_row_states===2911&&six.remaining_six_row_arrows===5453,"saved six identity");
need(parent.schema==="p196-saved-fifth-gap-interval-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.mode==="binary_last"&&parent.product_nodes===2929&&parent.remaining_product_transitions===5463,"sixth identity");
need(same(g.node_fields,["fifth_parent_id","new_interval_prefix_code"])&&same(g.parent_node_fields,["parent_id","twelve_prefix_code"])&&same(g.middle_node_fields,["parent_product_id","new_prefix_code"])&&same(g.ancestor_node_fields,["parent_five_row_id","prefix_code"]),"payload schemas");
need(g.nodes.length===2929&&g.adjacency.length===2929&&g.parent_node_payloads.length===2921&&g.middle_node_payloads.length===2915&&g.ancestor_node_payloads.length===2913&&rows.length===159&&five.length===2911,"payload sizes");
const lows=rows.map(r=>{need(nat(r.p)&&r.p<6&&COL.every(c=>nat(r[c])&&r[c]<=18)&&(r.b===0||r.b===1),"row bounds");const z=Math.floor((r.w+r.b)/10),x=Math.floor((r.z+z)/10);need(z<=1&&x<=1,"derived ports");return [r.b,z,x];});
const base=g.nodes.map(n=>{const f=g.parent_node_payloads[n[0]],m=g.middle_node_payloads[f[0]],a=g.ancestor_node_payloads[m[0]],b=five[a[0]];need(b&&b.path.length===5,"inherited history");return b;});
let edges=0;for(let u=0;u<2929;u++){const a=g.adjacency[u];need(new Set(a).size===a.length,"saved edge uniqueness");edges+=a.length;for(const v of a){need(nat(v)&&v<2929,"saved target");for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"saved overlap");need(rows[base[v].path[4]].p===(rows[base[u].path[4]].p+1)%6,"clock edge");}}
need(edges===5463,"saved edge total");return {input,six,parent,g,rows,lows,base};
}



function mapSeventhInputs(rawBase,rawSix,rawSixth,rawParent){
 const prior=mapSixthInputs(rawBase,rawSix,rawSixth),s=INPUTS[3];
 need(typeof rawParent==="string"&&bytes(rawParent)===s[2]&&sha256Utf8(rawParent)===s[1],"seventh immutable input");
 const parent=JSON.parse(rawParent),g=parent.graph;
 need(parent.schema==="p196-saved-sixth-triple-zero-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.product_nodes===2933&&parent.remaining_product_transitions===5472,"seventh identity");
 need(same(g.node_fields,["sixth_parent_id","triple_zero_prefix_code"])&&same(g.parent_graph,prior.g),"exact sixth parent payload");
 need(g.nodes.length===2933&&g.adjacency.length===2933,"seventh payload size");
 const base=g.nodes.map(n=>{need(nat(n[0])&&n[0]<2929&&nat(n[1])&&n[1]<2097152,"seventh state bounds");return prior.base[n[0]];});
 let edges=0;
 for(let u=0;u<2933;u++){need(new Set(g.adjacency[u]).size===g.adjacency[u].length,"seventh unique edges");edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){need(nat(v)&&v<2933,"seventh target");need(prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"seventh retained parent edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"seventh five-history overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"seventh clock");
  }
 }
 need(edges===5472,"seventh edge total");
 return{input:prior.input,six:prior.six,sixth:prior.parent,parent,g,rows:prior.rows,lows:prior.lows,base};
}
function mapEighthInputs(rawBase,rawSix,rawSixth,rawSeventh,rawParent){
 const prior=mapSeventhInputs(rawBase,rawSix,rawSixth,rawSeventh),s=INPUTS[4];
 need(typeof rawParent==="string"&&bytes(rawParent)===s[2]&&sha256Utf8(rawParent)===s[1],"eighth immutable input");
 const parent=JSON.parse(rawParent),g=parent.graph;
 need(parent.schema==="p196-saved-seventh-eleven-ninth-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.product_nodes===2943&&parent.remaining_product_transitions===5489,"eighth identity");
 need(same(g.node_fields,["seventh_parent_id","ninth_prefix_code"])&&same(g.parent_graph,prior.g),"exact seventh parent payload");
 need(g.nodes.length===2943&&g.adjacency.length===2943,"eighth payload size");
 const base=g.nodes.map(n=>{need(nat(n[0])&&n[0]<2933&&nat(n[1])&&n[1]<68719476736,"eighth state bounds");return prior.base[n[0]];});
 let edges=0;
 for(let u=0;u<2943;u++){need(new Set(g.adjacency[u]).size===g.adjacency[u].length,"eighth unique edges");edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){need(nat(v)&&v<2943,"eighth target");need(prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"eighth retained parent edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"eighth five-history overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"eighth clock");
  }
 }
 need(edges===5489,"eighth edge total");
 return{input:prior.input,six:prior.six,sixth:prior.sixth,seventh:prior.parent,parent,g,rows:prior.rows,lows:prior.lows,base};
}

function mapNinthInputs(rawBase,rawSix,rawSixth,rawSeventh,rawEighth,rawParent){
 const prior=mapEighthInputs(rawBase,rawSix,rawSixth,rawSeventh,rawEighth),s=INPUTS[5];
 need(typeof rawParent==="string"&&bytes(rawParent)===s[2]&&sha256Utf8(rawParent)===s[1],"ninth immutable input");
 const parent=JSON.parse(rawParent),g=parent.graph;
 need(parent.schema==="p196-saved-eighth-eleven-sixteen-filter-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.product_nodes===2943&&parent.remaining_product_transitions===5486,"ninth identity");
 need(same(g.node_fields,["eighth_parent_id"])&&same(g.parent_graph,prior.g)&&g.all_parent_ids_preserved===true&&g.identity_parent_embedding===true,"exact identity eighth parent");
 need(g.nodes.length===2943&&g.adjacency.length===2943,"ninth payload size");
 const base=g.nodes.map((n,i)=>{need(n.length===1&&n[0]===i,"identity ninth coordinates");return prior.base[i];});
 let edges=0;
 for(let u=0;u<2943;u++){
  need(new Set(g.adjacency[u]).size===g.adjacency[u].length,"ninth unique edges");edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<2943&&prior.g.adjacency[u].includes(v),"exact ninth retained edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"ninth five-row overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"ninth clock");
  }
 }
 need(edges===5486,"ninth edge total");
 return{input:prior.input,six:prior.six,sixth:prior.sixth,seventh:prior.seventh,eighth:prior.parent,parent,g,rows:prior.rows,lows:prior.lows,base};
}


function mapInputs(raws) {
 need(PARENT!==null&&typeof PARENT==="object","future parent is UNBOUND");
 need(/^[0-9a-f]{40}$/.test(PARENT.blob)&&/^[0-9a-f]{64}$/.test(PARENT.sha256)&&nat(PARENT.bytes)&&PARENT.bytes>0,"exact future parent identity");
 need(nat(PARENT.nodes)&&PARENT.nodes>0&&PARENT.nodes<=LIMIT.nodes&&nat(PARENT.edges)&&PARENT.edges<=LIMIT.edges,"future parent counts");
 need(Array.isArray(raws)&&raws.length===7,"six ancestors and exact tenth result");
 const prior=mapNinthInputs(...raws.slice(0,6)),raw=raws[6];
 need(typeof raw==="string"&&bytes(raw)===PARENT.bytes&&sha256Utf8(raw)===PARENT.sha256,"exact tenth raw bytes");
 const parent=JSON.parse(raw),g=parent.graph;
 need(parent.schema==="p196-saved-ninth-eleven-sixteen-high-tail-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","completed tenth schema");
 need(parent.product_nodes===PARENT.nodes&&parent.remaining_product_transitions===PARENT.edges,"bound tenth counts");
 need(same(g.node_fields,["ninth_parent_id","high_tail_prefix_code"])&&same(g.parent_graph,prior.g),"exact entire ninth parent context");
 need(g.nodes.length===PARENT.nodes&&g.adjacency.length===PARENT.nodes,"tenth payload size");
 const base=g.nodes.map(n=>{
  need(Array.isArray(n)&&n.length===2&&nat(n[0])&&n[0]<2943&&nat(n[1])&&n[1]<2097152,"tenth ID and old monitor");
  return prior.base[n[0]];
 });
 let total=0;
 for(let u=0;u<PARENT.nodes;u++){
  need(Array.isArray(g.adjacency[u])&&new Set(g.adjacency[u]).size===g.adjacency[u].length,"tenth unique stored arrows");
  total+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<PARENT.nodes&&prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"tenth exact retained parent arrow");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"tenth five-row overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"tenth clock seam");
  }
 }
 need(total===PARENT.edges,"exact saved tenth edge total");
 // Actual outgoing high ports are propagated right-to-left from the
 // fixed uniform-right boundary. They are not independent carry choices.
 const highs=prior.rows.map(r=>{
  const hx=Math.floor((r.x+Math.floor(U[r.p]/10))/10);
  const hz=Math.floor((r.z+hx)/10),hw=Math.floor((r.w+hz)/10);
  need([hw,hz,hx].every(h=>h===0||h===1),"binary derived high ports");
  return[hw,hz,hx];
 });
 return{...prior,ninth:prior.parent,parent,g,base,highs};
}
function accept(bundle) {
 need(bundle&&bundle.status==="ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED"&&Array.isArray(bundle.entries)&&bundle.entries.length===SOURCES.length,"actual three-source acceptance");
 for(let i=0;i<SOURCES.length;i++){
  const a=bundle.entries[i],s=SOURCES[i];
  need(a.module===s[0]&&a.source_sha256===s[1]&&a.source_bytes===s[2]&&a.audited_endpoints===s[3]&&a.object_sha256===s[4],"exact accepted source/object/audits");
  need(a.status==="passed"&&a.strict_exit===0&&a.replay_exit===0&&a.audit_exit===0&&a.same_object===true,"actual strict replay and audit");
  need(nat(a.object_bytes)&&a.object_bytes>0&&/^[0-9a-f]{40}$/.test(a.receipt_commit)&&/^[0-9a-f]{64}$/.test(a.target_receipt_sha256),"original object/receipt identity");
  need(a.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&a.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","accepted runtime");
 }
 return bundle;
}


function refine(raws,bundle) {
 need(!consumed,"this new query is already consumed");consumed=true;
 const started=Date.now();let stage="bindings",edgeVisits=0,searchCalls=0;
 const cases=[];
 try {
 const accepted=accept(bundle),ctx=mapInputs(raws),{input,six,parent,g,rows,lows,highs,base}=ctx;
 const deadline=()=>need(Date.now()-started<=LIMIT.overall_ms,"fixed deadline");
 const checker=createLinkedChecker();
 const keyOf=p=>p.join(",");
 const parameters=(ds,c)=>ds.map(d=>rows[d][COL[c]])
   .concat(ds.slice(0,5).map(d=>lows[d][c]),ds.slice(0,5).map(d=>highs[d][c]));
 const asPorts=p=>({a:p.slice(0,6),l:p.slice(6,11),h:p.slice(11,16)});
 const oldIndex=new Map();
 need(Array.isArray(six.support_checks)&&six.support_checks.length===1805&&six.support_case_count===1805,"original saved case table");
 for(let i=0;i<six.support_checks.length;i++){
  const p=six.support_checks[i].parameters;
  need(Array.isArray(p)&&p.length===16&&p.every(nat),"old case sixteen parameters");
  const key=keyOf(p);
  if(!oldIndex.has(key))oldIndex.set(key,[]);
  oldIndex.get(key).push(i);
 }
 const cache=new Map();
 function caseId(p,use) {
  need(p.length===16&&p.slice(0,6).every(x=>nat(x)&&x<=18)&&p.slice(6).every(x=>x===0||x===1),"exact bounded sixteen ports");
  const key=keyOf(p),oldIds=oldIndex.get(key);
  need(oldIds!==undefined,"tuple must already occur in saved six-row support data");
  if(cache.has(key)){
   const id=cache.get(key);cases[id].uses++;return id;
  }
  need(cases.length<LIMIT.distinct_tuples,"fixed distinct-tuple bound");deadline();
  // Never read/pass the older selected ten-value witness. Complete
  // rejection must exhaust ALL compatible outer and inner choices.
  searchCalls++;
  const r=checker.findFirst(asPorts(p));deadline();
  need(r&&typeof r.supported==="boolean","complete checker returned a decision");
  if(r.supported){
   need(r.status==="SUPPORTED_WITH_EXACT_WITNESS"&&r.witness!==null&&r.exhaustedAllBranches===false,"positive checker contract");
   need(checker.verifyWitness(asPorts(p),r.witness),"full same twenty-one-value witness");
  }else{
   need(r.status==="UNSUPPORTED_AFTER_COMPLETE_FINITE_SEARCH"&&r.witness===null&&r.exhaustedAllBranches===true,"negative exhausts every branch");
  }
  const id=cases.length;
  cases.push({id,parameters:p.slice(),old_support_case_ids:oldIds.slice(),
   supported:r.supported,witness:r.witness,exhausted_all_branches:r.exhaustedAllBranches,
   first_use:use,uses:1,lean_verified:false});
  cache.set(key,id);return id;
 }
 function lookup(p) {
  const key=keyOf(p);need(cache.has(key),"all control/cycle tuples already queried");
  return cache.get(key);
 }
 const nodes=Array.from({length:PARENT.nodes},(_,i)=>[i]);
 const adj=Array.from({length:PARENT.nodes},()=>[]),cuts=[],edgeCases=[];
 stage="one_new_linked_edge_filter";
 for(let u=0;u<PARENT.nodes;u++){
  deadline();
  for(const v of g.adjacency[u]){
   need(++edgeVisits<=LIMIT.edges,"edge visit bound");
   const ds=base[u].path.concat(base[v].path[4]);
   need(ds.length===6,"one stored five-row history plus target");
   let mask=0,ids=[];
   if(rows[ds[0]].p%2===0){
    ids=COL.map((_,c)=>caseId(parameters(ds,c),{source_id:u,target_id:v,column:c}));
    for(let c=0;c<3;c++)if(!cases[ids[c]].supported)mask|=1<<c;
   }
   edgeCases.push([u,v,mask,...ids]);
   if(mask)cuts.push([u,v,mask,...ids]);else adj[u].push(v);
  }
 }
 const edgeCount=adj.reduce((n,a)=>n+a.length,0);
 need(edgeVisits===PARENT.edges&&edgeCount+cuts.length===PARENT.edges,"every original edge kept or cut exactly once");
 need(searchCalls===cases.length&&cases.length<=oldIndex.size&&cases.length<=1805,"one complete search per distinct exact tuple");
 const endRow=u=>base[u].path[4];


 const oldCycle=parent.analysis.cycle,oldCycleChecks=[];
 if(oldCycle!==null){
  const pos=oldCycle.row_fields.indexOf("product_id");
  need(pos>=0&&oldCycle.rows.length===oldCycle.length,"parent literal fields");
  const ids=oldCycle.rows.map(r=>r[pos]),n=ids.length;
  need(n>0&&n%6===0,"parent literal clock");
  for(let i=0;i<n;i++){
   const u=ids[i],v=ids[(i+1)%n];
   need(nat(u)&&u<PARENT.nodes&&g.adjacency[u].includes(v),"parent literal seam");
   for(let j=0;j<5;j++)need(base[u].path[j]===endRow(ids[((i-4+j)%n+n)%n]),"parent literal history wraps");
   const ds=base[u].path.concat(endRow(v)),cs=rows[ds[0]].p%2===0?COL.map((_,c)=>lookup(parameters(ds,c))):[];
   let mask=0;for(let c=0;c<cs.length;c++)if(!cases[cs[c]].supported)mask|=1<<c;
   need(adj[u].includes(v)===(mask===0),"parent literal cached decision");
   oldCycleChecks.push({source_id:u,target_id:v,column_mask:mask,case_ids:cs});
  }
 }
 const uniform=parent.controls.uniform_reference_six_cycle_product_ids;
 need(Array.isArray(uniform)&&uniform.length===6,"saved uniform cycle");
 for(let i=0;i<6;i++){
  const u=uniform[i],v=uniform[(i+1)%6];
  need(nat(u)&&u<PARENT.nodes&&nat(v)&&v<PARENT.nodes,"uniform IDs");
  const r=rows[endRow(u)];
  need(COL.every(c=>r[c]===U[r.p])&&adj[u].includes(v),"all uniform seams");
 }
 deadline();stage="one_new_scc";

  const count=nodes.length, reverse=Array.from({length:count},()=>[]);
  for(let u=0;u<count;u++) {
    need(new Set(adj[u]).size===adj[u].length,"product adjacency uniqueness");
    for(const v of adj[u])reverse[v].push(u);
  }
  const visited=new Uint8Array(count), order=[];
  let visits=0;
  for(let root=0;root<count;root++)if(!visited[root]) {
    visited[root]=1;
    const stack=[[root,0]];
    while(stack.length) {
      if((++visits&2047)===0)deadline();
      const top=stack[stack.length-1], u=top[0];
      if(top[1]<adj[u].length) {
        const v=adj[u][top[1]++];
        if(!visited[v]) { visited[v]=1; stack.push([v,0]); }
      } else { order.push(u); stack.pop(); }
    }
  }
  need(order.length===count,"complete product finishing order");
  const component=new Int32Array(count); component.fill(-1);
  const members=[];
  for(let oi=order.length-1;oi>=0;oi--) {
    const root=order[oi];
    if(component[root]>=0)continue;
    const id=members.length, current=[], stack=[root];
    component[root]=id;
    while(stack.length) {
      const u=stack.pop(); current.push(u);
      if((++visits&2047)===0)deadline();
      for(const v of reverse[u])if(component[v]<0) { component[v]=id; stack.push(v); }
    }
    members.push(current);
  }




const nonreference=u=>{const r=rows[endRow(u)];return r.x!==U[r.p];};
const summaries=members.map((m,id)=>({id,nodes:m.length,cyclic:m.length>1||adj[m[0]].includes(m[0]),nonreference_x_nodes:m.reduce((n,u)=>n+(nonreference(u)?1:0),0)})),cyclic=summaries.filter(s=>s.cyclic),nonref=cyclic.filter(s=>s.nonreference_x_nodes>0);
let cycle=null,rank=null;
if(nonref.length){
let first=-1;for(let u=0;u<count;u++)if(summaries[component[u]].cyclic&&nonreference(u)){first=u;break;}
const cid=component[first],next=adj[first].find(v=>component[v]===cid);need(next!==undefined,"internal cycle edge");let ids;
if(next===first)ids=[first];
else{const previous=new Int32Array(count);previous.fill(-1);const queue=[next];previous[next]=next;
for(let at=0;at<queue.length&&previous[first]<0;at++)for(const v of adj[queue[at]])if(component[v]===cid&&previous[v]<0){previous[v]=queue[at];queue.push(v);}
need(previous[first]>=0,"actual SCC return");const path=[first];for(let u=first;u!==next;){u=previous[u];path.push(u);}path.reverse();ids=[first].concat(path.slice(0,-1));}
const dense=ids.map(endRow),n=ids.length,windowCases=[];need(n>0&&n%6===0,"six-clock closure");
for(let i=0;i<n;i++){const u=ids[i],v=ids[(i+1)%n],pu=nodes[u][0],pv=nodes[v][0];
need(adj[u].includes(v)&&g.adjacency[pu].includes(pv),"cycle exact parent edge");
need(rows[dense[(i+1)%n]].p===(rows[dense[i]].p+1)%6,"cycle clock seam");
for(let j=0;j<5;j++)need(base[pu].path[j]===dense[((i-4+j)%n+n)%n],"cycle history wraps");
const ds=Array.from({length:6},(_,j)=>dense[(i+j)%n]);
if(rows[ds[0]].p%2===0){
 const cs=COL.map((_,c)=>lookup(parameters(ds,c)));
 need(cs.every(id=>cases[id].supported),"all cyclic linked windows supported");
 windowCases.push({start_offset:i,case_ids:cs});
}
}
cycle={length:n,component_id:cid,
 row_fields:["product_id","tenth_parent_id","ninth_parent_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","high_w","high_z","high_x","high_tail_prefix_code"],
 rows:ids.map(u=>{const d=endRow(u),r=rows[d];return[u,u,g.nodes[u][0],d,input.original_ids[d],r.p,r.w,r.z,r.x,r.b,lows[d][1],lows[d][2],...highs[d],g.nodes[u][1]];}),
 linked_window_cases:windowCases,all_parent_edges:true,all_five_row_wraps:true,all_linked_wraps:true,
 all_old_masks_retained_by_parent_edges:true,
 nonreference_x_positions:ids.flatMap((u,i)=>nonreference(u)?[i]:[]),
 lean_verified:false,hidden_witnesses_shared_only_within_each_window:true,
 hidden_period_assumed:false,physical_realization_claimed:false};
}else{
const edges=Array.from({length:members.length},()=>new Set()),indegree=new Int32Array(members.length);
for(let u=0;u<count;u++)for(const v of adj[u])if(component[u]!==component[v])edges[component[u]].add(component[v]);
for(const a of edges)for(const v of a)indegree[v]++;
const queue=[];for(let i=0;i<indegree.length;i++)if(indegree[i]===0)queue.push(i);
for(let at=0;at<queue.length;at++)for(const v of edges[queue[at]])if(--indegree[v]===0)queue.push(v);
need(queue.length===members.length,"condensation acyclic");const values=new Int32Array(members.length);
for(let i=queue.length-1;i>=0;i--)for(const v of edges[queue[i]])values[queue[i]]=Math.max(values[queue[i]],values[v]+1);
for(let u=0;u<count;u++)for(const v of adj[u])if(component[u]!==component[v])need(values[component[u]]>values[component[v]],"strict cross-component rank");
need(cyclic.every(s=>s.nonreference_x_nodes===0),"reference-only recurrence");
rank={status:"COMPUTATIONAL_CERTIFICATE_CANDIDATE_PENDING_LEAN",component_values:Array.from(values),every_cyclic_component_has_reference_x:true,physical_coverage_claimed:false};
}







 deadline();stage="serialization";
 const cutCounts=[0,0,0];for(const r of cuts)for(let c=0;c<3;c++)if(r[2]&(1<<c))cutCounts[c]++;
 const result={
  schema:"p196-saved-tenth-linked-six-filter-v1",status:"COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN",
  ancestor_inputs:INPUTS,parent_input:PARENT,checker_source:CHECKER,accepted_prerequisites:accepted,
  new_predicate:{name:"UniformSixRelaxationProbe.FiniteLinkedMaskProjection.LinkedSixMask",
   columns:COL,even_start_only:true,observed_offsets:[0,1,2,3,4,5],source_low_high_offsets:[0,1,2,3,4],
   target_inlet_and_high_free:true,tuple_order:"six coefficients, five actual low ports, five actual outgoing high ports",
   cache_key:"all sixteen exact Nat values; one complete check per distinct tuple",
   negative_decisions_exhaust_all_outer_witnesses:true,old_selected_outer_witness_used_for_rejection:false,
   shared_scope:"two inward layers and v5 within one six-row window; no equality imposed across different windows"},
  parent_nodes:PARENT.nodes,parent_arrows:PARENT.edges,product_nodes:count,
  candidate_product_transitions:edgeVisits,rejected_transitions:cuts.length,
  remaining_product_transitions:edgeCount,cuts_by_column:cutCounts,
  linked_case_count:cases.length,linked_search_calls:searchCalls,
  negative_case_ids:cases.filter(c=>!c.supported).map(c=>c.id),linked_cases:cases,
  graph:{node_fields:["tenth_parent_id"],nodes,adjacency:adj,parent_graph:g,
   all_parent_ids_preserved:true,identity_parent_embedding:true,
   edge_decision_fields:["source_id","target_id","column_mask","even_w_case_id","even_z_case_id","even_x_case_id"],
   odd_edge_decision_suffix_empty:true,edge_decisions:edgeCases,
   rejected_fields:["source_id","target_id","column_mask","w_case_id","z_case_id","x_case_id"],rejected:cuts,
   every_edge_projects_to_exact_retained_parent_edge:true},
  analysis:{component_count:members.length,component_ids:Array.from(component),component_summaries:summaries,
   cyclic_component_count:cyclic.length,nonreference_x_cyclic_component_count:nonref.length,cycle,rank,
   nonreference_definition:"observed x differs from uniform clock[phase]",old_SCC_repeated:false},
  controls:{parent_literal_cached_edge_checks:oldCycleChecks,
   uniform_reference_six_cycle_product_ids:uniform.slice(),
   all_searched_tuples_have_original_saved_case_ids:true,all_positive_witnesses_fully_rechecked:true,
   all_edges_accounted_exactly_once:true},
  kernel_certificate_interface:{
   negative:"Each negative tuple separately needs a kernel proof Search.search p=false, then Search.search_eq_false_iff_not_supported p. JS exhaustion alone is not a Lean theorem.",
   positive:"For a returned cycle, each even six-row/column case exports one full 21-value witness for kernel Valid verification and supported_iff_valid.",
   graph:"Counts, SCCs and any rank remain computational until separately certified; no physical coverage follows."},
  coordinate_scope:{observed_columns:"w=K,z=K+1,x=K+2",core_c:["K+1","K+2","K+3"],
   common_width:"K+5<M",linked_horizon:"t+5<=T",linked_origin:"origin(u)+4<=K through t..t+5",
   source_rows:"0..4; coefficient target5 may equal T; no terminal inlet/high premise",
   high_port_mapping:"hx=floor((x+floor(uniform(phase)/10))/10); hz=floor((z+hx)/10); hw=floor((w+hz)/10)",
   low_port_mapping:"lw=b; lz=floor((w+b)/10); lx=floor((z+lz)/10)",
   inherited_premises:"All parent membership, uniform-right, phase, time, width, origin and mask-coverage assumptions remain separate",
   combined_old_ninth_contract:"t+8<=T and origin(u)+6<=K through nine rows if that combined physical adapter is used",
   finite_absolute_columns_only:true,all_time_fixed_K_claimed:false,physical_coverage_or_converse_claimed:false},
  execution:{invocations:1,new_products:0,new_edge_filters:1,new_scc_analyses:1,
   new_linked_search_calls:searchCalls,old_support_solver_calls:0,old_queries_repeated:0,
   old_graph_filters_repeated:0,compiler_or_checker_calls:0,external_durable_consumed_guard_required:true},
  resources:{limits:LIMIT,elapsed_ms:Date.now()-started},
  scope:"One necessary linked-witness refinement of one exact saved finite relaxation.",
  lean_verified:false,physical_realization_claimed:false,P196_decided:false};
 const encoded=JSON.stringify(result);need(bytes(encoded)<=LIMIT.result_bytes,"result bound");deadline();return result;
 }catch(error){
  return{schema:"p196-saved-tenth-linked-six-filter-v1",status:"INCOMPLETE",stage,
   reason:String(error&&error.message||error),edge_visits:edgeVisits,linked_search_calls:searchCalls,
   partial_linked_cases:cases,execution:{invocations:1,automatic_retry_permitted:false,
    no_adoptable_adjacency:true,compiler_or_checker_calls:0},elapsed_ms:Date.now()-started};
 }
}
return Object.freeze({refine});
}
