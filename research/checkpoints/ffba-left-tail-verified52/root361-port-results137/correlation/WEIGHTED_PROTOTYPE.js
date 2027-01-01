function(tables,maxDepth=2,stateLimit=4096,cacheLimit=8192) {
const P=tables.image481,N=523*30*481*9*11*3,banks=Array.from({length:maxDepth+1},()=>[]),indices=Array.from({length:maxDepth+1},()=>new Map()),moves=Array.from({length:maxDepth+1},()=>new Map()),outCache=new Map();
function boundSet(m,k,v){if(m.size>=cacheLimit&&!m.has(k))m.delete(m.keys().next().value);m.set(k,v);}
function unpack(g){const f=g%3;g=Math.floor(g/3);const r=g%11;g=Math.floor(g/11);const m=g%9;g=Math.floor(g/9);const i=g%481;g=Math.floor(g/481);return [Math.floor(g/30),g%30,i,m,r,f];}
function pack(v){return (((((v[0]*30+v[1])*481+v[2])*9+v[3])*11+v[4])*3+v[5]);}
function baseStep(g,x){const v=unpack(g);return pack([tables.safe3.table[v[0]][x],tables.guard30.table[v[1]][x],P.table[v[2]][x],(v[3]+x)%9,(10*v[4]+x)%11,v[5]===0?(x===9?0:(x<9?1:2)):v[5]]);}
function put(d,v){const key=v.base+"|"+v.pairs.map(x=>x.join(",")).join(";")+"|"+v.extras.map(x=>x.join(",")).join(";");if(indices[d].has(key))return indices[d].get(key);if(banks[d].length>=stateLimit)throw Error("weighted state limit depth "+d);const id=banks[d].length;banks[d].push({...v,key});indices[d].set(key,id);return id;}
for(let d=1;d<=maxDepth;d++)put(d,{base:0,pairs:[[0,0],[1,0]],extras:[]});
function step(d,id,x){const key=id+"/"+x;if(moves[d].has(key))return moves[d].get(key);let next;
if(d===0)next=baseStep(id,x);
else{const s=banks[d][id],pairs=new Map(),extras=new Map();
for(const[p,c]of s.pairs){
for(const e of P.arcs[p])if(e.output===x){const v=[e.target,step(d-1,c,e.input)];pairs.set(v.join(","),v);}
for(const e of P.ends[p])if(e.extra===x){const v=[c,e.inputCenter===null?0:e.inputCenter/2+1];extras.set(v.join(","),v);}
}
const cmp=(a,b)=>a[0]-b[0]||a[1]-b[1];
next=put(d,{base:baseStep(s.base,x),pairs:[...pairs.values()].sort(cmp),extras:[...extras.values()].sort(cmp)});
}
boundSet(moves[d],key,next);return next;}
function observation(d,id,slot){const ck=d+"/"+id+"/"+slot;if(outCache.has(ck))return outCache.get(ck);let value;
if(d===0)value=unpack(id).concat(slot).join("/");
else{const s=banks[d][id],tags=new Set(),center=slot===0?null:2*(slot-1);for(const[p,c]of s.pairs)for(const e of P.ends[p])if(e.extra===null&&e.center===center)tags.add("0:"+observation(d-1,c,e.inputCenter===null?0:e.inputCenter/2+1));if(slot===0)for(const[c,sc]of s.extras)tags.add("1:"+observation(d-1,c,sc));value=unpack(s.base).concat(slot).join("/")+"|["+[...tags].sort().join(";")+"]";}
boundSet(outCache,ck,value);return value;}
function run(word,d=maxDepth){let id=0;for(const c of word.slice(0,-1))id=step(d,id,c.charCodeAt(0)-97);const slot=word.charCodeAt(word.length-1)-65;return {word,depth:d,id,state:d?banks[d][id]:{base:id},observation:observation(d,id,slot)};}
return {run,step,observation,unpack,banks,indices,moves,N};
}