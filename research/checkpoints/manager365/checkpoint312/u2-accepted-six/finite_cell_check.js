function runCellChecks() {
  const cases = [["B4",1,1,0,[0,0,0]],["B5",9,0,0,[4,0,1]],["C4",0,1,1,[9,1,1]],["C5",4,1,1,[11,1,1]]];
  return cases.map(([name,y,l,h,expected]) => {
    const solutions=[];
    for(let x=0;x<=18;x++) for(let lo=0;lo<=1;lo++) for(let bi=0;bi<=1;bi++)
      if(lo===Math.floor((x+l)/10) && h===Math.floor((x+bi)/10) && y+10*(lo+h)===2*x+l+bi) solutions.push([x,lo,bi]);
    return {name,expected,solutions,pass:JSON.stringify(solutions)===JSON.stringify([expected])};
  });
}
