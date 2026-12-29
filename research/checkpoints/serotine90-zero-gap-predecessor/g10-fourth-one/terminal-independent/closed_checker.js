function closedScalarEvidence(source, def) {
  const terminalPairs=new Set(), terminalWitnesses=[];
  for(let g=0;g<=18;g++)for(let z=0;z<=1;z++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++){
    const e=g%10+1+Math.floor((g+z)/10);
    if(Math.floor((e+x)/10)!==0)continue;
    const b=e%10+(e+x)%10,d=b%10+(b+y)%10;
    if(d>9)continue;
    terminalPairs.add(JSON.stringify([g,e]));
    terminalWitnesses.push([g,e,b,d,z,x,y]);
  }
  const pairs=[...terminalPairs].map(JSON.parse).sort((a,b)=>a[0]-b[0]), matched=[];
  for(let u=9;u<=11;u++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){
    const v=2*u+1+x-20;if(v<0)continue;
    const r=2*v+y,g=2*r+z;
    if(!pairs.some(([gg])=>gg===g))continue;
    matched.push([u,v,r,g,x,y,z]);
  }
  const rows=(def(source,"OneMatchedFifthCases").match(/\([^()]*\)/g)||[])
    .map(row=>[...row.matchAll(/\b(?:u|v|r|g|x|y|z)\s*=\s*(\d+)/g)].map(m=>Number(m[1])))
    .filter(x=>x.length===7);
  return {terminal_pairs:pairs,terminal_witnesses:terminalWitnesses,matched_rows:matched,definition_rows:rows};
}
// This is the finite computation used for aec965a4. It is not a Lean proof or native gate.
