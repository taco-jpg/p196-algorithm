function verifyGrowingQ(source,author){
 const B=[0n,1n], enc=x=>JSON.parse(JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v));
 const eq=(x,y)=>JSON.stringify(enc(x))===JSON.stringify(enc(y));
 const names=["growingControlR","growingControlH","growingControlQ","growingControlA","growingControlTarget"],keys=["r","h","q","a","target"],rows={};
 names.forEach((name,k)=>{
  const m=source.match(new RegExp("def "+name+" : Nat → Nat\\n([\\s\\S]*?)(?=\\n\\n)"));
  if(!m||!m[1].includes("| _ => 0"))throw Error(name);
  const cells=[...m[1].matchAll(/\| (\d+) => (\d+)/g)];
  if(cells.some((v,i)=>Number(v[1])!==i))throw Error("indices");
  rows[keys[k]]=cells.map(v=>BigInt(v[2]));
 });
 const step=row=>{
  const carries=[0n],digits=[];
  for(const x of row){const t=x+carries.at(-1);digits.push(t%10n);carries.push(t/10n);}
  const terminal=carries.at(-1),extended=terminal?digits.concat(terminal):digits;
  return{width:row.length,carries,terminal,digits,extended,nextWidth:extended.length,nextColumns:extended.map((x,i)=>x+extended[extended.length-1-i])};
 };
 const actual=Object.fromEntries(keys.map(k=>[k,step(rows[k])])),fields=[];
 const add=(statement,pass)=>{fields.push({field:fields.length+1,statement,pass});if(!pass)throw Error(statement);};
 for(const k of keys.slice(0,4)){const row=rows[k];add("Admissible "+k,row.length>0&&row[0]>0n&&row.every((x,i)=>x<=18n&&x===row[row.length-1-i]&&(i!==row.length-1-i||x%2n===0n)));}
 [0n,0n,1n,0n].forEach((c,i)=>add("terminal "+keys[i],actual[keys[i]].terminal===c));
 [8,8,9,9].forEach((w,i)=>add("nextWidth "+keys[i],actual[keys[i]].nextWidth===w));
 const edges=[];
 for(let i=0;i<4;i++){const a=keys[i],b=keys[i+1],cells=actual[a].nextColumns.map((x,j)=>({index:j,actual:x,expected:rows[b][j],pass:x===rows[b][j]}));add("full join "+a+" -> "+b,actual[a].nextWidth===rows[b].length&&cells.every(c=>c.pass));edges.push({a,b,cells});}
 [13n,5n,9n,9n].forEach((x,i)=>add("final prefix "+i,actual.a.nextColumns[i]===x));
 const q=rows.q,h=rows.h,r=rows.r,qc=actual.q.carries,hc=actual.h.carries,rc=actual.r.carries;
 const b=qc[7],c=qc[6],d=qc[5];
 const qProfile=[q[0]===15n,qc[1]===1n,q[1]===6n+9n*b,qc[2]===b,q[2]===8n+9n*c,qc[3]===c,q[3]===1n+9n*d,qc[4]===d];
 const hProfile=[h[0]===7n,hc[1]===0n,hc[7]===1n,h[1]===13n+4n*b,hc[2]===1n,hc[6]===b,h[2]===3n+10n*b+5n*c,hc[3]===b,hc[5]===1n-c,h[3]===10n*(1n-c)+(5n-b)*d,hc[4]===1n-c,hc[4]===(b+d+1n)%2n];
 const rProfile=[r[0]===3n,rc[1]===0n,rc[7]===1n,r[1]===16n+2n*b,rc[2]===1n,rc[6]===1n,r[2]===11n+5n*b+2n*c,rc[3]===1n,rc[5]===c,r[3]===4n+5n*c+(3n-b)*d,rc[4]===c,rc[4]===1n-(1n-b)*d];
 add("GrowingQHead",qProfile.every(Boolean));add("NongrowingHHead(1,1,0)",eq([b,c,d],[1n,1n,0n])&&hProfile.every(Boolean));add("NongrowingRHead(1,1,0)",rProfile.every(Boolean));
 const scalar=[],masks=n=>Array.from({length:2**n},(_,m)=>Array.from({length:n},(_,i)=>BigInt((m>>(n-1-i))&1)));
 const ng=(name,n,f)=>{
  const solutions=[];let examined=0;
  for(const params of masks(n))for(let x=0n;x<=18n;x++)for(const z of B){
   examined++;const [l,hi,y,X,U,Z]=f(params),u=(x+l)/10n;
   if((x+z)/10n!==hi||(x+l)%10n+(x+z)%10n!==y)continue;
   const pass=x===X&&u===U&&z===Z;solutions.push({params,x,u,z,pass});if(!pass)throw Error(name);
  }scalar.push({name,examined,satisfiers:solutions.length,solutions,pass:true});
 };
 ng("ng_fifteen",0,()=>[0n,0n,15n,7n,0n,1n]);
 ng("ng_q_second",1,([b])=>[0n,1n,6n+9n*b,13n+4n*b,1n,b]);
 ng("ng_q_third",2,([b,c])=>[1n,b,8n+9n*c,3n+10n*b+5n*c,b,1n-c]);
 ng("ng_q_fourth",3,([b,c,d])=>[b,1n-c,1n+9n*d,10n*(1n-c)+(5n-b)*d,1n-c,(b+d+1n)%2n]);
 ng("ng_seven",0,()=>[0n,0n,7n,3n,0n,1n]);
 ng("ng_h_second",1,([b])=>[0n,1n,13n+4n*b,16n+2n*b,1n,1n]);
 ng("ng_h_third",2,([b,c])=>[1n,1n,3n+10n*b+5n*c,11n+5n*b+2n*c,1n,c]);
 ng("ng_h_fourth",3,([b,c,d])=>[1n,c,10n*(1n-c)+(5n-b)*d,4n+5n*c+(3n-b)*d,c,1n-(1n-b)*d]);
 const grow=(name,vs,prev,target,bitWanted,k)=>{
  const solutions=[];let examined=0;
  for(const v of vs)for(let x=0n;x<=18n;x++)for(const t of B)for(const bit of B){
   examined++;const u=(x+v)/10n,z=(x+t)/10n;
   if(target(bit)!==(x+v)%10n+(prev(v)+z)%10n)continue;
   const pass=bit===bitWanted&&x===k+9n*z&&u===z;solutions.push({v,x,t,bit,u,z,pass});if(!pass)throw Error(name);
  }scalar.push({name,examined,satisfiers:solutions.length,solutions,pass:true});
 };
 grow("g_h_second",[1n],()=>16n,b=>13n+4n*b,0n,6n);
 grow("g_h_third",B,v=>6n+9n*v,c=>3n+5n*c,1n,2n);
 grow("g_h_fourth",B,v=>2n+9n*v,d=>5n*d,1n,3n);
 {const solutions=[];let examined=0;
  for(let x=0n;x<=18n;x++)for(const z of B){examined++;if(x+1n<7n||(x+1n-7n)%10n||((x+z)/10n!==1n))continue;const u=(x+1n-7n)/10n,pass=x===16n&&u===1n;solutions.push({x,z,u,pass});if(!pass)throw Error("outer");}
  scalar.push({name:"g_outer_seven",examined,satisfiers:solutions.length,solutions,pass:true});
 }
 const agreement={rows:keys.every(k=>eq(rows[k],author.control.rows[k].map(BigInt))),carries:keys.slice(0,4).every(k=>eq(actual[k].carries,author.control.actual[k].carries.map(BigInt))),joins:keys.slice(0,4).every(k=>eq(actual[k].nextColumns,author.control.actual[k].nextColumns.map(BigInt))),scalar_satisfiers:scalar.every(x=>author.scalar_checks.find(y=>y.name===x.name)?.satisfiers===x.satisfiers)};
 if(!Object.values(agreement).every(Boolean))throw Error("author mismatch");
 return enc({schema:"p196-growing-q-independent-direct-verification-v1",status:"PASS",literal_cells:Object.values(rows).reduce((n,v)=>n+v.length,0),rows,actual,edges,closed_fields:fields,profiles:{q:qProfile,h:hProfile,r:rProfile,bits:[b,c,d]},scalar,agreement,coverage:"Each bounded x=0..18 and every free high bit/parameter bit is checked. All quotient-defined low/high bits are computed, not assumed. Outer u is solved from its linear equality over nonnegative integers.",scope:"One source-literal forward control and twelve local scalar implications only; no inverse target census and no Lean execution."});
}
