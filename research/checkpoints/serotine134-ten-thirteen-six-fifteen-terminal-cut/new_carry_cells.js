function checkNewTerminalCells(selected){
 const isCell=(x,lo,hi,y,a,d)=>x<=18&&a<=1&&d<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+d)/10)&&y+10*(a+hi)===2*x+lo+d;
 const specs={
  thirdP:{bits:["b"],port:v=>[0,1,6+9*v.b],want:v=>[13+4*v.b,1,v.b]},
  fourthP:{bits:["b","e","c"],port:v=>[1,v.b,5+2*v.e+9*v.c],want:v=>[2+10*v.b+v.e+4*v.c,v.b,v.c]},
  thirdQ:{bits:["b"],port:v=>[1,0,13+4*v.b],want:v=>[6+2*v.b,0,0]},
  fourthQ:{bits:["b","e","c"],port:v=>[0,0,2+10*v.b+v.e+4*v.c],want:v=>[1+5*v.b+2*v.c,0,v.e]},
  thirdR:{bits:["b"],port:v=>[0,1,6+2*v.b],want:v=>[13+v.b,1,0]},
  fourthR:{bits:["b","c"],port:v=>[1,0,1+5*v.b+2*v.c],want:v=>[2*v.b+v.c,0,v.b]}
 };
 const rows=[];
 for(const name of selected){const s=specs[name];if(!s)throw Error("unknown new cell");for(let mask=0;mask<2**s.bits.length;mask++){
  const v=Object.fromEntries(s.bits.map((k,i)=>[k,(mask>>i)&1])),[lo,hi,y]=s.port(v),solutions=[];
  for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let d=0;d<=1;d++)if(isCell(x,lo,hi,y,a,d))solutions.push([x,a,d]);
  const want=s.want(v);rows.push({name,bits:v,port:{lo,hi,y},expected:want,solutions,pass:JSON.stringify(solutions)===JSON.stringify([want]),states_checked:76});
 }}
 return{schema:"p196-new-terminal-cell-diagnostic-v1",selected,rows,cases:rows.length,states_checked:rows.reduce((a,r)=>a+r.states_checked,0),failures:rows.filter(r=>!r.pass).length,scope:"Only new six-cell family; no retained donor suite executed."};
}
