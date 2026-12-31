
/* New bounded scalar fixtures only. No inverse graph, actual orbit or saved profiles.
 * The optional forced yf8 fixture deliberately violates exactly the ninth Y reverse cut.
 */
function ninthBridgeFixtures(){
  const div=n=>Math.floor(n/10),rem=n=>n%10;
  function make(s,w8,w9,wf9,zf9,yf9,df8,xf7,forceYf8){
    const t=0,wf8=div(w9+wf9),wf7=div(w8+wf8),wf6=div(t+wf7);
    const zs=rem(s)+rem(1+div(s+wf6)),zt=rem(t+div(s))+rem(s+wf6);
    const zv=rem(w8+div(t+div(s)))+rem(t+wf7);
    const zn=rem(w9+div(w8+div(t+div(s))))+rem(w8+wf8);
    const zf8=div(zn+zf9),zf7=div(zv+zf8),zf6=div(zt+zf7);
    const ys=rem(zs+1)+rem(zs+zf6),yt=rem(zt+div(zs+1))+rem(zt+zf7);
    const yv=rem(zv+div(zt+div(zs+1)))+rem(zv+zf8);
    const yn=rem(zn+div(zv+div(zt+div(zs+1))))+rem(zn+zf9);
    const yf8=forceYf8===undefined?div(yn+yf9):forceYf8,yf7=div(yv+yf8),yf6=div(yt+yf7);
    const ds=rem(ys)+rem(ys+yf6),dt=rem(yt+div(ys))+rem(yt+yf7);
    const dv=rem(yv+div(yt+div(ys)))+rem(yv+yf8);
    const df7=div(dv+df8),df6=div(dt+df7);
    const xs=rem(ds)+rem(5+div(ds+df6)),xt=rem(dt+div(ds))+rem(ds+df6);
    const xv=rem(dv+div(dt+div(ds)))+rem(dt+df7);
    const xf6=div(xt+xf7);
    return{s,t,w8,w9,zs,zt,zv,zn,ys,yt,yv,yn,ds,dt,dv,xs,xt,xv,
      wf6,wf7,wf8,wf9,zf6,zf7,zf8,zf9,yf6,yf7,yf8,yf9,df6,df7,df8,xf6,xf7};
  }
  function check(v){
    const {s,t,w8,w9,zs,zt,zv,zn,ys,yt,yv,yn,ds,dt,dv,xs,xt,xv,
      wf6,wf7,wf8,wf9,zf6,zf7,zf8,zf9,yf6,yf7,yf8,yf9,df6,df7,df8,xf6,xf7}=v;
    const b={sCase:s===8||s===17,tCase:t===0,w8Bound:w8<=18,
      fw6:wf6===div(t+wf7),fw7:wf7===div(w8+wf8),fw8:wf8===div(w9+wf9),
      wz6:zs===rem(s)+rem(1+div(s+wf6)),wz7:zt===rem(t+div(s))+rem(s+wf6),
      wz8:zv===rem(w8+div(t+div(s)))+rem(t+wf7),
      wz9:zn===rem(w9+div(w8+div(t+div(s))))+rem(w8+wf8),
      zy6:ys===rem(zs+1)+rem(zs+zf6),zy7:yt===rem(zt+div(zs+1))+rem(zt+zf7),
      zy8:yv===rem(zv+div(zt+div(zs+1)))+rem(zv+zf8),
      zy9:yn===rem(zn+div(zv+div(zt+div(zs+1))))+rem(zn+zf9),
      yd6:ds===rem(ys)+rem(ys+yf6),yd7:dt===rem(yt+div(ys))+rem(yt+yf7),
      yd8:dv===rem(yv+div(yt+div(ys)))+rem(yv+yf8),
      dx6:xs===rem(ds)+rem(5+div(ds+df6)),dx7:xt===rem(dt+div(ds))+rem(ds+df6),
      dx8:xv===rem(dv+div(dt+div(ds)))+rem(dt+df7),
      fz6:zf6===div(zt+zf7),fz7:zf7===div(zv+zf8),fz8:zf8===div(zn+zf9),
      fy6:yf6===div(yt+yf7),fy7:yf7===div(yv+yf8),fy8:yf8===div(yn+yf9),
      fd6:df6===div(dt+df7),fd7:df7===div(dv+df8),fx6:xf6===div(xt+xf7),
      xPort:div(xs+xf6)===1};
    for(const q of["wf6","wf7","wf8","wf9","zf6","zf7","zf8","zf9","yf6","yf7","yf8","yf9","df6","df7","df8","xf6","xf7"])b["bit_"+q]=v[q]<=1;
    return{hypotheses:b,failed:Object.entries(b).filter(([,p])=>!p).map(([n])=>n),
      conclusion:xs===15&&4<=xt&&xt<=7&&4<=xv&&(xt!==6||xv<=10)&&(xt!==7||7<=xv)};
  }
  const specs=[
    {name:"z8=9 gives x8=6",args:[8,9,1,0,0,0,0,0],expected:6},
    {name:"z8=9 gives x8=7",args:[17,9,1,0,0,0,1,0],expected:7},
    {name:"z8=10/far8=0 gives x8=8",args:[8,9,10,0,0,0,0,0],expected:8},
    {name:"z8=10/far8=0 gives x8=9",args:[17,9,14,0,0,1,0,0],expected:9},
    {name:"ninth correlation forces exact x8=10",args:[8,9,9,1,1,0,0,0],expected:10},
    {name:"s=17 retains exact ninth correlation",args:[17,9,9,1,1,0,0,0],expected:10}
  ];
  const rows=specs.map(s=>{const values=make(...s.args),r=check(values);return{name:s.name,values,...r,pass:r.failed.length===0&&r.conclusion&&values.xt===6&&values.xv===s.expected};});
  const broken=make(8,9,9,1,1,0,0,0,1),br=check(broken);
  rows.push({name:"apparent x8=11 violates exactly the new ninth Y cut",values:broken,...br,pass:br.failed.length===1&&br.failed[0]==="fy8"&&broken.xt===6&&broken.xv===11&&!br.conclusion});
  return{schema:"p196.eight-zero-ninth.local-fixtures.v1",scope:"Seven explicitly chosen local scalar fixtures only; no full-profile or graph enumeration, actual-state occurrence or physical lift.",rows,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length};
}
return ninthBridgeFixtures;
