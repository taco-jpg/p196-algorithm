// Exact finite local tip relation; no cap or seed search.
function main(log) {
  const B=[5,4,4,5], C=[0,10,9,11], E=[1,1,8,8], H=[11,6,10,3]; // codes 10=(0,9),11=(9,0), low first
  const bulk=[B,C,E,H], pairs=Array.from({length:12},(_,i)=>i<10?[i,i]:i===10?[0,9]:[9,0]);
  const mod=(x,m)=>((x%m)+m)%m;
  function encode(a,b){if(a===b&&a>=0&&a<=9)return a;if(a===0&&b===9)return 10;if(a===9&&b===0)return 11;throw Error(`nonpair ${a},${b}`);}
  function assert(x,msg){if(!x)throw Error(msg);}
  function norm(raw,c){let ds=[],cs=[c];for(const x of raw){let a=x+c;ds.push(a%10);c=Math.floor(a/10);cs.push(c);}return [ds,cs];}
  function evolve(p,prev,cl,al,cr=0,ar=0){
    const w=[prev,...p].map(i=>pairs[i]);
    const raws=k=>p.map((_,i)=>w[i][k]+w[i+1][k]);
    const [L]=norm(raws(0),cl),[R0]=norm(raws(1).reverse(),cr),R=R0.reverse();
    const q=L.map((x,i)=>x+R[i]),[,ac]=norm(q,al),[,bc0]=norm(q.slice().reverse(),ar),bc=bc0.reverse();
    return q.map((x,i)=>encode(x-9*bc[i],x-9*ac[i+1]));
  }
  const code=(r,x,y)=>(r*12+x)*12+y, decode=s=>[Math.floor(s/144),Math.floor(s/12)%12,s%12];
  const enc=(d,s)=>576*d+s, retreat=3456, unpack=e=>[Math.floor(e/576),e%576];
  function graph(t){
    const G=Array.from({length:576},()=>new Set());
    for(let r=0;r<4;r++){
      const p=bulk[t], p1=bulk[(t+1)%4], p2=bulk[(t+2)%4], tail=Array.from({length:24},(_,j)=>p[(r+j+1)%4]);
      for(let x=0;x<12;x++)if(x!==p[r])for(let y=0;y<12;y++)for(let z=0;z<12;z++)
        for(let b=0;b<4;b++){
          const w=[y,x,...tail], o=evolve(w,z,b>>1,b&1);
          for(let j=5;j<20;j++)assert(o[j]===p1[mod(r+j-1,4)],"first reset");
          // Directly test independence of synthetic high carry choices on all retained outputs.
          for(let h=1;h<4;h++){const alt=evolve(w,z,b>>1,b&1,h>>1,h&1);for(let j=0;j<19;j++)assert(alt[j]===o[j],"first high-port");}
          for(let c=0;c<4;c++){
            const v=o.slice(1,19), a=evolve(v,o[0],c>>1,c&1);
            for(let j=7;j<11;j++)assert(a[j]===p2[(r+j)%4],"second reset");
            for(let h=1;h<4;h++){const alt=evolve(v,o[0],c>>1,c&1,h>>1,h&1);for(let j=0;j<11;j++)assert(alt[j]===a[j],"second high-port");}
            let d=-1;for(let j=0;j<11;j++)if(a[j]!==p2[(r+j)%4])d=j;
            const S=G[code(r,x,y)];
            if(d<0)S.add(retreat);else if(d===0)for(let u=0;u<12;u++)S.add(enc(0,code(r,a[0],u)));
            else S.add(enc(d,code((r+d)%4,a[d],a[d-1])));
          }
        }
    }
    return G;
  }
  const G0=graph(0),G2=graph(2), G4=Array.from({length:576},()=>new Set()), reach=new Set();
  for(let s=0;s<576;s++)for(const a of G0[s]){assert(a!==retreat,"B retreat");const [d,v]=unpack(a);assert(d>=1&&d<=4,"B advance");reach.add(v);for(const b of G2[v]){assert(b!==retreat,"reachable E retreat");const [e,w]=unpack(b);assert(d+e>=2&&d+e<=7,"four-epoch drift");G4[s].add(enc(d+e,w));}}
  const slow=G4.map(S=>[...S].filter(e=>Math.floor(e/576)===2).map(e=>e%576));
  for(let s=0;s<576;s++)for(const v of slow[s])assert(slow[v].length===0,"two consecutive slow edges");
  const nEdges=G=>G.reduce((a,s)=>a+s.size,0), nVertices=G=>G.filter(s=>s.size).length;
  const hist={};for(const S of G4)for(const e of S){const d=Math.floor(e/576);hist[d]=(hist[d]||0)+1;}
  assert(nEdges(G0)===1146&&nEdges(G2)===1686&&nEdges(G4)===1412,"counts");
  assert(reach.size===306&&slow.flat().length===18,"reach/slow");
  log(JSON.stringify({vertices:[nVertices(G0),nVertices(G2),nVertices(G4)],edges:[nEdges(G0),nEdges(G2),nEdges(G4)],reachableE:reach.size,retreatE:[...G2].filter(s=>s.has(retreat)).length,reachableRetreat:0,histogram:hist,slowEdges:slow.flat().length,maxConsecutiveSlow:1}));
  function value(ds){return ds.slice().reverse().reduce((n,d)=>10n*n+BigInt(d),0n);}
  function rev(n){return BigInt(n.toString().split("").reverse().join(""));}
  function step(n){return n+rev(n);}
  function red(J){const a=J.toString().split("").reverse().map(Number),m=a.length,q=a.map((x,i)=>x+a[m-1-i]),[,cs]=norm(q,0);return q.map((x,i)=>x-9*cs[m-i]);}
  const half=[1,1,0,9,...Array.from({length:76},(_,i)=>B[i%4])];
  let D=half.concat(half.slice().reverse()), m=D.length, J=10n**BigInt(m)+11n*value(D)+2n,N=10n**BigInt(m+3)-10n*J-2n;
  const fronts=[],heads=[],widths=[],seed=N.toString();
  for(let t=0;t<=8;t++){
    let f=-1;for(let i=0;i<40;i++)if(encode(D[i],D[D.length-1-i])!==bulk[t%4][i%4])f=i;
    fronts.push(f);heads.push(D.slice(0,2).join(""));widths.push(N.toString().length);
    if(t===8)break;
    const N1=step(N),N2=step(N1), D1=red(J), m1=D1.length,J1=10n**BigInt(m1)+11n*value(D1)+2n;
    assert(J1<10n**BigInt(m1+1),"true next gate");assert(N1.toString().length===N.toString().length+1&&N2.toString().length===N1.toString().length,"GF width");
    assert(N2===10n**BigInt(m1+3)-10n*J1-2n,"literal original identity");
    assert(N!==rev(N)&&N1!==rev(N1)&&N2!==rev(N2),"actual nonpalindromes");
    D=D1;m=m1;J=J1;N=N2;
  }
  assert(fronts.join(",")==="3,4,5,7,8,9,11,12,14","literal front check");
  log(JSON.stringify({source:seed,fronts,heads,widths,originalClocks:16}));
}
main(console.log);
