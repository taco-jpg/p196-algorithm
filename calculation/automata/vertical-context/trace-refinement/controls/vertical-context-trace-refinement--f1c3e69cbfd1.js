// Numeric checkpoint ONLY; no Lean theorem or all-horizon closure claimed.
// Original model blob bcecb454be5c5aa204e949a61f984be290ab5986. No arithmetic or checker changes.
// Reproduce from a clone with the original blob locally available:
//   git cat-file blob bcecb454be5c5aa204e949a61f984be290ab5986 > /tmp/vertical-model.json
//   node research/checkpoints/vertical-context-trace-refinement.js /tmp/vertical-model.json
// Signature: exact accepting flag, exact left product contexts, exact reverse product contexts.
// A projection certifies U = D union Pre(D) subset Q. Exact product BFS
// checks disjointness. Left-context equality alone proves its preservation:
// every quotient/protected reachable pair has the protected state in the
// shared left-context set, by induction on letters. Reverse contexts only
// restrict merges. No finite-horizon bound is used to build I1.
// On intersection, enumerate actual image(w) and retain only outputs
// accepted by the prior backward candidate. Add those output words to I,
// restart, and independently exhaust their source's strictly shortening
// descendant DAG to confirm the witness is spurious.
// The three trace words are not an invariant and the state budget is not
// a proof. The first header-18 scan and direct header-18 success are not
// newly certified by this checkpoint; I1 concerns subsequent none scans.

function run(V){
const A=V.A,I1=V.det(V.image(V.initial(),18));
function reverse(D){let T=Array.from({length:D.N},()=>Array.from({length:A},()=>[]));for(let u=0;u<D.N;u++)for(let x=0;x<A;x++)for(let v of D.T[u][x])T[v][x].push(u);return {N:D.N,T,starts:D.F.flatMap((f,u)=>f?[u]:[]),F:Array.from({length:D.N},(_,u)=>D.starts.includes(u))}}
function contexts(D,I,cap=1500000){let C=Array.from({length:D.N},()=>new Set()),Q=[];function add(u,v){if(!C[u].has(v)){if(Q.length>=cap)throw Error("ctxcap");C[u].add(v);Q.push(u*I.N+v)}}for(let u of D.starts)for(let v of I.starts)add(u,v);for(let k=0;k<Q.length;k++){let u=Math.floor(Q[k]/I.N),v=Q[k]%I.N;for(let x=0;x<A;x++)for(let a of D.T[u][x])for(let b of I.T[v][x])add(a,b)}return C.map(c=>[...c].sort((a,b)=>a-b).join(","))}
function quotient(D,I){let L=contexts(D,I),R=contexts(reverse(D),reverse(I)),keys=[],map=new Map(),ix=[],T=[],F=[];for(let u=0;u<D.N;u++){let k=+D.F[u]+"|"+L[u]+"|"+R[u];if(!map.has(k)){map.set(k,keys.length);keys.push(k);T.push(Array.from({length:A},()=>new Set()));F.push(D.F[u])}ix.push(map.get(k))}for(let u=0;u<D.N;u++)for(let x=0;x<A;x++)for(let v of D.T[u][x])T[ix[u]][x].add(ix[v]);return {N:keys.length,T:T.map(r=>r.map(s=>[...s])),F,starts:[...new Set(D.starts.map(u=>ix[u]))],keys,ix}}
function accepts(D,w){let S=new Set(D.starts);for(let x of w)S=new Set([...S].flatMap(u=>D.T[u][x]));return [...S].some(u=>D.F[u])}
function outputs(w){let M=new Map();function rec(j,s,out){if(j===w.length){if(s===30)M.set(out.join(","),out);return}for(let [t,y] of V.R[s][w[j]])rec(j+1,t,y<0?out:[...out,y])}rec(0,0,[]);return [...M.values()]}
function descendants(w){let S=new Map([[w.join(","),w]]),Q=[w],edges=0;for(let i=0;i<Q.length;i++){for(let a of outputs(Q[i])){edges++;if(a.length>=Q[i].length)throw Error("not shortening");let k=a.join(",");if(!S.has(k)){S.set(k,a);Q.push(a)}}}return {states:Q.length,edges,bad:Q.filter(a=>accepts(V.success(null),a))}}
function trie(words){let T=[Array.from({length:A},()=>[])],F=[false];for(let w of words){let u=0;for(let x of w){if(!T[u][x].length){T[u][x].push(T.length);T.push(Array.from({length:A},()=>[]));F.push(false)}u=T[u][x][0]}F[u]=true}return {N:T.length,T,F,starts:[0]}}
function verifyProjection(D,Q){if(D.starts.some(u=>!Q.starts.includes(Q.ix[u])))throw Error("start projection");for(let u=0;u<D.N;u++){if(D.F[u]&&!Q.F[Q.ix[u]])throw Error("final projection");for(let x=0;x<A;x++)for(let v of D.T[u][x])if(!Q.T[Q.ix[u]][x].includes(Q.ix[v]))throw Error("edge projection")}}
let W=new Map(),I=I1,report=[];
for(let iter=0;iter<8;iter++){let S=V.trim(V.success(null)),D=quotient(S,I),steps=[],failure=null,stop=null;verifyProjection(S,D);try{if(V.witness(D,I).yes)throw Error("success intersection");for(let k=1;k<=5;k++){let P=V.pre(D,null,50000),U=V.un(D,P),w=V.witness(U,I);if(w.yes){let out=outputs(w.xs).filter(a=>accepts(D,a));if(!accepts(I,w.xs)||accepts(D,w.xs)||!out.length)throw Error("incorrect pre witness");let closure=descendants(w.xs);if(closure.bad.length)throw Error("real success descendant");failure={k,w:w.xs,source:accepts(I1,w.xs)?"I1":"refinement",outputs:out,descendantAudit:closure,added:out.filter(a=>!W.has(a.join(","))).length};for(let a of out)W.set(a.join(","),a);break}let Q=quotient(U,I);verifyProjection(U,Q);if(V.witness(Q,I).yes)throw Error("quotient intersection");steps.push({k,pre:V.stats(P),quotient:V.stats(Q)});D=Q;if(D.N>10000){stop="state budget >10000";break}}}catch(e){stop=String(e)}report.push({iter,protected:V.stats(I),steps,failure,stop});if(!failure||!failure.added||stop)break;I=V.un(I1,trie([...W.values()]))}
return {I1:V.stats(I1),report,protectedWords:[...W.values()],closed:false}
}

const fs=require('node:fs');
const packet=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const V=new Function(packet.source+';return verticalModel()')();
console.log(JSON.stringify(run(V),null,2));

/* Observed exact replay:
{
  "I1": {
    "N": 312,
    "edges": 712,
    "starts": 1,
    "finals": 1
  },
  "report": [
    {
      "iter": 0,
      "protected": {
        "N": 312,
        "edges": 712,
        "starts": 1,
        "finals": 1
      },
      "steps": [
        {
          "k": 1,
          "pre": {
            "N": 202,
            "edges": 1094,
            "starts": 1,
            "finals": 1
          },
          "quotient": {
            "N": 69,
            "edges": 912,
            "starts": 2,
            "finals": 1
          }
        },
        {
          "k": 2,
          "pre": {
            "N": 1315,
            "edges": 17548,
            "starts": 2,
            "finals": 1
          },
          "quotient": {
            "N": 683,
            "edges": 14540,
            "starts": 3,
            "finals": 1
          }
        }
      ],
      "failure": {
        "k": 3,
        "w": [
          3,
          11,
          3,
          1,
          11,
          30,
          21,
          1,
          2,
          2,
          15,
          0,
          1,
          44
        ],
        "source": "I1",
        "outputs": [
          [
            11,
            39,
            3,
            0,
            0,
            29,
            1,
            2,
            44
          ],
          [
            11,
            39,
            3,
            0,
            0,
            29,
            1,
            3,
            44
          ]
        ],
        "descendantAudit": {
          "states": 121,
          "edges": 120,
          "bad": []
        },
        "added": 2
      },
      "stop": null
    },
    {
      "iter": 1,
      "protected": {
        "N": 324,
        "edges": 723,
        "starts": 2,
        "finals": 3
      },
      "steps": [
        {
          "k": 1,
          "pre": {
            "N": 202,
            "edges": 1094,
            "starts": 1,
            "finals": 1
          },
          "quotient": {
            "N": 70,
            "edges": 914,
            "starts": 2,
            "finals": 1
          }
        }
      ],
      "failure": {
        "k": 2,
        "w": [
          11,
          39,
          3,
          0,
          0,
          29,
          1,
          2,
          44
        ],
        "source": "refinement",
        "outputs": [
          [
            3,
            0,
            0,
            12,
            3,
            2,
            44
          ]
        ],
        "descendantAudit": {
          "states": 21,
          "edges": 20,
          "bad": []
        },
        "added": 1
      },
      "stop": null
    },
    {
      "iter": 2,
      "protected": {
        "N": 331,
        "edges": 730,
        "starts": 2,
        "finals": 4
      },
      "steps": [
        {
          "k": 1,
          "pre": {
            "N": 202,
            "edges": 1094,
            "starts": 1,
            "finals": 1
          },
          "quotient": {
            "N": 75,
            "edges": 930,
            "starts": 2,
            "finals": 1
          }
        },
        {
          "k": 2,
          "pre": {
            "N": 1429,
            "edges": 17890,
            "starts": 2,
            "finals": 1
          },
          "quotient": {
            "N": 688,
            "edges": 14429,
            "starts": 3,
            "finals": 1
          }
        },
        {
          "k": 3,
          "pre": {
            "N": 13079,
            "edges": 273431,
            "starts": 3,
            "finals": 1
          },
          "quotient": {
            "N": 10929,
            "edges": 246475,
            "starts": 4,
            "finals": 1
          }
        }
      ],
      "failure": null,
      "stop": "state budget >10000"
    }
  ],
  "protectedWords": [
    [
      11,
      39,
      3,
      0,
      0,
      29,
      1,
      2,
      44
    ],
    [
      11,
      39,
      3,
      0,
      0,
      29,
      1,
      3,
      44
    ],
    [
      3,
      0,
      0,
      12,
      3,
      2,
      44
    ]
  ],
  "closed": false
}
*/
