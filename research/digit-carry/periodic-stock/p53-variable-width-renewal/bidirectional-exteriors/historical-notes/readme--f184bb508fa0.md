# P53 exact bidirectional temporal-column synthesis (2027-01-01)

OPEN, not Lean verified. Required free-calendar-periodic-quotient README blob 6a3479530600c012fd178632b52cd794058515f7 read; main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275 reports no accepted existence proof. Three known free-port core cycles (48,24,24) from p53-nested-free-port-core used without altering their genuine centers.

## Physical construction

At fixed exterior column i, phase t has inward port (l,h,z). Here l is incoming low carry, h is outgoing high carry, and z is preceding high emitted digit on growth (otherwise -1). For q in [0,18], v in {0,1}, define u=floor((q+l)/10), A=q+l-10u, B=q+v-10h; require B in [0,9]. Flat emits q'=A+B and next port (u,v,-1); growth emits q'=A+z and next port (u,v,B). This is exact because the high emitted digit shifts one place when ordinary normalization appends a leading carry. A spatial edge requires cyclic q'=q_(t+1) simultaneously at every temporal phase. Inverse enumeration uses the identical local tuples indexed by the destination port, not an approximate reverse arithmetic rule.

The true exterior start is (0,g,1) on growth and (0,0,-1) on flat. For positive initial outer coefficient in every phase, any path to the core stock port (b,1-b,9b) on growth and (b,1-b,-1) on flat gives a fixed-width physical exterior. Nines loop at this stock port. Attach the exact periodic true center from the previous checkpoint with sufficiently many symmetric nine pairs; its stripped pair count r_C is the reserve increment at each clock. On growth the outer cut uses one high neighbor digit, and the center's own growth accounts for the added coefficient column; the center's removed nine pairs enter the reserve. The stock mismatch prevents palindromicity (on flat opposing carry emits 0 versus 9; on growth a stock of at least two retains an opposing pair). The resulting exact periodic exterior plus center would imply all-time safety by induction. No such path was found here.

A second construction starts from the P53 stock port rather than the exterior root. Its fixed-width connector can be appended directly to the known P53 exterior, which is padded to width 53 with nines. If the connector reaches the core port then the same renewal argument applies. The 636 individual physical phase-column edges of the known P53 return were checked in both forward and inverse tables including the exact high carry from the suffix. This is a computational control, not kernel verification.

## Runs

Run node search.js. Six bidirectional searches, with explicit limits, no witnesses. Direct searches and the 48-phase connector were truncated. The two 24-phase fixed-cut connector searches exhausted the forward reachable set; independent closure replay follows.

```json
[
  {
    "T": 12,
    "states": 9,
    "edges": 9,
    "complete": true,
    "targets": []
  },
  {
    "T": 24,
    "states": 65,
    "edges": 65,
    "complete": true,
    "targets": [
      {
        "period": 24,
        "reached": false
      },
      {
        "period": 24,
        "reached": false
      }
    ]
  },
  {
    "T": 36,
    "states": 513,
    "edges": 513,
    "complete": true,
    "targets": []
  },
  {
    "T": 48,
    "states": 4097,
    "edges": 4097,
    "complete": true,
    "targets": [
      {
        "period": 48,
        "reached": false
      },
      {
        "period": 24,
        "reached": false
      },
      {
        "period": 24,
        "reached": false
      }
    ]
  }
]
```

Independent replay: append the closure function below to the source (or invoke it after main) and print [12,24,36,48].map(closure).
```js
function closure(T){let p=Array.from({length:T},(_,i)=>P[i%12]),a=stock(p),S=new Set([a]),Q=[a],edges=0;for(let i=0;i<Q.length;i++){for(let [n] of adj(Q[i],false)){edges++;if(!S.has(n)){S.add(n);Q.push(n)}if(S.size>=100000||edges>=200000)return{T,states:S.size,edges,complete:false}}}return{T,states:S.size,edges,complete:true,targets:cores.filter(c=>T%c.period===0).map(c=>({period:c.period,reached:S.has(stock(Array.from({length:T},(_,i)=>c.b[i%c.period])))}))}}
```

These closures only rule out fixed spatial alignment for the indicated periods/ports, not a moving-cut connector, other temporal multiples or other exterior/center families. The next constructive target is a sheared connector with nonzero left-stock transport per lap, which cannot be represented by a fixed-column temporal cycle. No unconditional existence or global impossibility theorem. Local runtime has no Lean executable. Serotine authenticated status did not disclose an available slot; no agent was registered or interrupted.
