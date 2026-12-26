function enumerateThirteenAffine(){
 const cell=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const rows=[];let assignments=0;
 for(let z=0;z<=1;z++)for(let f=0;f<=1;f++)for(let e=0;e<=1;e++)for(let g=0;g<=1;g++){
  if(g>e+f)continue;
  let paths=[{p:[],lo:[0],hi:[0]}];const out=[13,7+9*z,1+9*f,2*e+9*g];
  for(const y of out){const next=[];for(const q of paths)for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){assignments++;if(cell(x,q.lo.at(-1),q.hi.at(-1),y,a,b))next.push({p:q.p.concat(x),lo:q.lo.concat(a),hi:q.hi.concat(b)});}paths=next;}
  rows.push({z,f,e,g,out,predecessors:paths});
 }
 return{predicate:"Four consecutive NgCell relations starting with low/high0 for output [13,7+9z,1+9f,2e+9g]; z,f,e,g bits; g<=e+f. No assumed f<=z.",bounds:{bits:[0,1],columns:[0,18],cells:4},assignments,rows,claim:"Computational necessary local covers only. No actual occurrence or global result."};
}
