function enumerateEarlierM11(input){
 const phases=input.phases,older=[],groups=new Map();let choices=0,compatible=0;
 for(const phase of phases)for(let M=0;M<=18;M++)for(let mask=0;mask<32;mask++){
  choices++;const after=[0,1,2,3,4].map(k=>(mask>>k)&1);
  const MlowNext=Math.floor((M+1)/10),Mback=Math.floor((M+after[0])/10);
  const K=M+12+Mback-10*(MlowNext+1);
  if(K<0||K>18)continue;
  const values=[K],lowNext=[],currentBack=phase.backs;
  let ok=true;
  for(let n=0;n<4;n++){
   const v=values[n],low=phase.lower[n],bn=after[n+1],b=currentBack[n];
   if(v<0||v>18||Math.floor((v+bn)/10)!==b){ok=false;break;}
   const ln=Math.floor((v+low)/10);lowNext.push(ln);
   const output=2*v+low+bn-10*(ln+b);values.push(output);
  }
  if(!ok||values[4]<0||values[4]>18)continue;
  const F=values[4];
  for(const [rowIndex,g]of input.predecessor_groups.entries()){
   if(g.tuple[0]!==F||!g.phases.includes(phase.Fprevious))continue;
   for(const afterF of[0,1]){
    if(!g.free_ports.some(p=>p[0]===phase.Fprevious&&p[1]===afterF))continue;
    const Fl=phase.Fprevious>=10?1:0;
    if(Math.floor((F+Fl)/10)!==g.tuple[4]||Math.floor((F+afterF)/10)!==g.tuple[5])continue;
    compatible++;
    const tuple=[phase.Fprevious,M,...values,...g.tuple.slice(1,8),MlowNext,Mback,...lowNext,...after.slice(1)];
    const key=JSON.stringify(tuple);
    if(!groups.has(key))groups.set(key,{tuple,parent_row:rowIndex,free_ports:[]});
    groups.get(key).free_ports.push([after[0],afterF]);
    older.push({phase:phase.Fprevious,M,K,J:values[1],C:values[2],B:values[3],F,parent_row:rowIndex,after,MlowNext,Mback,lowNext,afterF});
   }
  }
 }
 const out=[...groups.values()].map(g=>({...g,free_ports:[...new Map(g.free_ports.map(x=>[JSON.stringify(x),x])).values()]}));
 return{schema:"p196-earlier-M11-next-column-preparation-v1",status:"COMPUTATIONAL_PREPARATION_ONLY_NOT_LEAN",choices,compatible,group_count:out.length,tuple_columns:["previousF","M","K","J","C","B","F","A","E","D","nextLowerF","currentBackF","nextLowerA","currentBackA","nextLowerM","currentBackM","nextLowerK","nextLowerJ","nextLowerC","nextLowerB","followingBackK","followingBackJ","followingBackC","followingBackB"],free_port_columns:["followingBackM","followingBackF"],groups:out,models:older,source_inlet:input.source_inlet,parent_predecessor_source:input.parent_predecessor_source,meaning:"Necessary scalar join only. The exact full15 predecessor table is consumed, not recomputed; no actual orbit or realizability claim.",native:null};
}