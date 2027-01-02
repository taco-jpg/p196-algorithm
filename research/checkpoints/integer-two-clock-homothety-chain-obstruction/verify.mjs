console.log(JSON.stringify((()=>{const P=1000,R=Array.from({length:P},(_,x)=>100*(x%10)+10*(Math.floor(x/10)%10)+Math.floor(x/100));function add(h,l,c){let t=h+R[l]+c,g=t>=P?1:0,H=g?Math.floor(t/10):t,L=(l+R[h])%P;return [H,L,g]}
const ids=new Map(),verts=[],edges=[];function id(h,l){let k=h*P+l;if(!ids.has(k)){ids.set(k,verts.length);verts.push([h,l])}return ids.get(k)}
let types=0,maxMultiplier=0;
for(let h=100;h<P;h++)for(let l=0;l<P;l++)for(let c1=0;c1<2;c1++){let[h1,l1,g1]=add(h,l,c1);for(let c2=0;c2<2;c2++){let[h2,l2,g2]=add(h1,l1,c2),p=10**(g1+g2);let lo=Math.max(2,Math.floor(p*h2/(h+1))+1),hi=Math.ceil(p*(h2+1)/h)-1;for(let k=lo;k<=hi;k++)if((k*l)%P===l2){types++;maxMultiplier=Math.max(maxMultiplier,k);let u=id(h1,l1);for(let c3=0;c3<2;c3++){let[h3,l3,g3]=add(h2,l2,c3),v=id(h3,l3);edges.push([u,v,g2+g3,h,l,k,c1,c2,c3,g1,g2,g3,h2,l2]);}}}}
let out=Array.from({length:verts.length},()=>[]),ind=new Int32Array(verts.length);for(let e of edges){out[e[0]].push(e);ind[e[1]]++}
let q=[],d=new Int32Array(verts.length),parent=Array(verts.length);for(let i=0;i<verts.length;i++)if(!ind[i])q.push(i);for(let v of q)for(let e of out[v]){let w=e[1];if(d[w]<d[v]+1){d[w]=d[v]+1;parent[w]=e}if(--ind[w]===0)q.push(w)}
let m=Math.max(...d),idx=d.indexOf(m),path=[];while(parent[idx]){let e=parent[idx];path.unshift([verts[e[0]],verts[e[1]],...e.slice(2)]);idx=e[0]}
if(types!==765||verts.length!==727||edges.length!==1530||q.length!==verts.length||m!==4)throw Error('graph');
let checks=[];const rev=n=>BigInt([...String(n)].reverse().join('')),f=n=>n+rev(n),pref=n=>[Number(String(n).slice(0,3)),Number(String(n).slice(-3))];
for(let n of [11350458864954n,1135046n*(10n**25n-1n),55n*10n**10n*(10n**14n-1n),BigInt('4'+'6'.repeat(9)+'5'),909909n,198n]){if(String(n).length<6)continue;let y=f(n),z=f(y),w=f(z);if(z%n)continue;let k=Number(z/n),a=ids.get(pref(y)[0]*P+pref(y)[1]),b=ids.get(pref(w)[0]*P+pref(w)[1]);if(!edges.some(e=>e[0]===a&&e[1]===b&&e[5]===k))throw Error('literal edge '+n);checks.push([String(n),k,pref(y),pref(w)])}
return {types,vertices:verts.length,edges:edges.length,maxMultiplier,topologicalVertices:q.length,maxPath:m,path,literalChecks:checks};})(),null,2));
