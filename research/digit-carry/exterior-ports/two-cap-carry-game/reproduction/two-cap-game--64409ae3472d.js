// Exact full-clock two-cap plus interior-class game. No finite-width cutoff.
function twoCapEngine(){
  const cls=q=>q===0?1:q===9?2:q===11?4:q<9?8:16;
  const enc=(g,l,h,p)=>g?(l*2+h)*10+p:l*2+h;
  const dec=(g,s)=>g?[s>=20?1:0,Math.floor(s/10)%2,s%10]:[Math.floor(s/2),s%2,0];
  const N=[4,40],tables=N.map((n,g)=>Array.from({length:n},(_,s)=>{
    const [l,h,p]=dec(g,s);
    return Array.from({length:19},(_,q)=>{
      const out=[];
      for(let j=0;j<2;j++){
        if(Math.floor((q+j)/10)!==h)continue;
        const L=(q+l)%10,H=(q+j)%10,c=Math.floor((q+l)/10);
        out.push({t:enc(g,c,j,H),y:L+(g?p:H)});
      }
      return out;
    });
  }));
  // Exactly all possible nonempty middle words, with both input and output class masks.
  // Each reachable finite state corresponds to a genuine finite word, not a guessed carry.
  const cache=[new Map(),new Map()];
  function middle(g,start){
    if(cache[g].has(start))return cache[g].get(start);
    const n=N[g],seen=new Uint8Array(n*1024),todo=[start*1024],sets=Array.from({length:32},()=>[]);
    seen[start*1024]=1;
    for(let i=0;i<todo.length;i++){
      const z=todo[i],s=z>>10,im=(z>>5)&31,om=z&31;
      if(im)sets[im].push([s,om]);
      for(let q=0;q<=18;q++)for(const {t,y} of tables[g][s][q]){
        const w=t*1024+(im|cls(q))*32+(om|cls(y));
        if(!seen[w]){seen[w]=1;todo.push(w);}
      }
    }
    cache[g].set(start,sets);
    return sets;
  }
  // State: fixed outer k coefficients, fixed inner m coefficients,
  // genuine center digit (10 means even), and exact set of middle classes.
  function good(v){
    let a=v.mask;
    for(const q of v.head)a|=cls(q);
    for(const q of v.tail)a|=cls(q);
    if(v.c!==10)a|=cls(2*v.c);
    return Boolean((a&20)&&(v.head[0]!==11||(a&26)));
  }
  function terminal(g,s,c){
    const [l,h,p]=dec(g,s);
    if(c===10){
      if(l!==h)return null;
      return {c:g?p:10,born:null};
    }
    if(Math.floor((2*c+l)/10)!==h)return null;
    const d=(2*c+l)%10;
    return g?{c:10,born:p+d}:{c:d,born:null};
  }
  function edges(v,visit){
    let count=0;
    // Callback may stop search on first desired edge.
    const push=(g,head,s,om)=>{
      function end(i,state,tail){
        if(i===v.tail.length){
          const t=terminal(g,state,v.c);if(!t)return false;
          let newMask=om,newTail=tail;
          if(t.born!==null){
            if(tail.length){newMask|=cls(tail[0]);newTail=[...tail.slice(1),t.born];}
            else newMask|=cls(t.born);
          }
          count++;
          return visit({head,tail:newTail,c:t.c,mask:newMask},g)===true;
        }
        for(const {t,y} of tables[g][state][v.tail[i]])if(end(i+1,t,[...tail,y]))return true;
        return false;
      }
      return end(0,s,[]);
    };
    for(let g=0;g<2;g++){
      function begin(i,s,head){
        if(i===v.head.length){
          for(const [t,om] of middle(g,s)[v.mask])if(push(g,head,t,om))return true;
          return false;
        }
        for(const {t,y} of tables[g][s][v.head[i]])if(begin(i+1,t,[...head,y]))return true;
        return false;
      }
      if(begin(0,enc(g,0,g,g?1:0),[]))break;
    }
    return count;
  }
  function abstract(q,c,k,m){
    if(q.length<k+m+1)throw Error("empty unknown middle");
    return {head:q.slice(0,k),tail:m?q.slice(-m):[],c:c===null?10:c,mask:q.slice(k,q.length-m).reduce((a,b)=>a|cls(b),0)};
  }
  function key(v){return [v.head.join(","),v.tail.join(","),v.c,v.mask].join(";");}
  function realize(q,c){
    const a=q.map(v=>Math.min(v,9)).join(""),b=q.map(v=>v-Math.min(v,9)).reverse().join("");
    return BigInt(a+(c===null?"":c)+b);
  }
  function fold(n){const s=String(n),q=[];for(let i=0;i<Math.floor(s.length/2);i++)q.push(+s[i]+ +s[s.length-1-i]);return {q,c:s.length%2?+s[Math.floor(s.length/2)]:null};}
  return {cls,good,edges,abstract,key,realize,fold,cache};
}
function solveSmall(E){
  const N=18*19*11*31;
  const pack=v=>(((v.head[0]-1)*19+v.tail[0])*11+v.c)*31+v.mask-1;
  const unpack=id=>{const mask=id%31+1;id=Math.floor(id/31);const c=id%11;id=Math.floor(id/11);return {head:[Math.floor(id/19)+1],tail:[id%19],c,mask};};
  let lose=new Uint8Array(N),bad=0,work=0;
  for(let i=0;i<N;i++)if(!E.good(unpack(i))){lose[i]=1;bad++;}
  const ranks=[bad];let n=bad;
  for(let t=1;;t++){
    const next=lose.slice();let added=0;
    for(let i=0;i<N;i++)if(!lose[i]){
      work+=E.edges(unpack(i),v=>{if(lose[pack(v)]){next[i]=1;added++;return true;}return false;});
    }
    n+=added;ranks.push(added);lose=next;
    if(added===0||n===N)break;
  }
  let winner=null;
  if(n<N){const i=lose.findIndex(v=>!v);winner=unpack(i);}
  return {states:N,initialBad:bad,losing:n,winning:N-n,ranks,edgeCallbacks:work,winner};
}
function tests(E){
 let checks=0,goodControls=0,seed=196;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
 for(let j=0;j<10000;j++){
   let k=1+rnd(3),m=rnd(3),l=k+m+1+rnd(10),q=[1+rnd(18),...Array.from({length:l-1},()=>rnd(19))],c=rnd(11);if(c===10)c=null;
   const x=E.realize(q,c),y=x+BigInt(String(x).split("").reverse().join("")),f=E.fold(y),u=E.abstract(q,c,k,m),v=E.abstract(f.q,f.c,k,m),target=E.key(v);let found=false;
   E.edges(u,w=>{if(E.key(w)===target){found=true;return true;}return false;});
   if(!found)throw Error("missing actual edge: "+x);
   if(E.good(u)){if(String(y)===String(y).split("").reverse().join(""))throw Error("false safety");goodControls++;}
   checks++;
 }
 return {checks,goodControls};
}
if(typeof require!=="undefined"&&require.main===module){const E=twoCapEngine();console.log(JSON.stringify({tests:tests(E),result:solveSmall(E)},null,2));}
if(typeof module!=="undefined")module.exports={twoCapEngine,solveSmall,tests};
