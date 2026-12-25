function verifyLiteralControl58(source, api) {
  const definitions = {};
  for (const match of source.matchAll(/^def (\w+) : Nat → Nat\n((?:  \| .+\n)+)/gm)) {
    const entries = [...match[2].matchAll(/  \| (\d+) => (\d+)/g)].map(x => [Number(x[1]), Number(x[2])]);
    if (!entries.every((x,i) => x[0] === i) || !match[2].includes("| _ => 0")) throw new Error("noncontiguous literal");
    definitions[match[1]] = entries.map(x => x[1]);
  }
  const at = (name,i) => definitions[name][i] || 0;
  const value = (name,width) => {
    let result=0n, place=1n;
    for(let i=0;i<width;i++){result+=BigInt(at(name,i))*place;place*=10n;}
    return result;
  };
  const trace = (name,width) => {
    const cuts=[0], digits=[];
    for(let i=0;i<width;i++){const total=at(name,i)+cuts[i];digits.push(total%10);cuts.push(Math.floor(total/10));}
    const clock=cuts[width], nextWidth=clock===0?width:width+1;
    const actualDigits=clock===0?digits:[...digits,clock];
    const next=Array.from({length:nextWidth},(_,i)=>actualDigits[i]+actualDigits[nextWidth-1-i]);
    return {cuts,digits:actualDigits,clock,nextWidth,next};
  };
  const admissible = (name,width) => width>0 && at(name,0)>0 &&
    Array.from({length:width},(_,i)=>i).every(i=>at(name,i)<=18&&at(name,i)===at(name,width-1-i)&&
      (i!==width-1-i || at(name,i)%2===0));
  const reverse = n => {
    let reversed=0n;
    for(let remaining=n;remaining>0n;remaining/=10n)reversed=10n*reversed+remaining%10n;
    return reversed;
  };
  const resultFields = [];
  for(let index=0;index<api.fields.length;index++){
    const field=api.fields[index];
    let m,actual,expected,detail;
    if((m=field.match(/^Admissible (\d+) (\w+)$/))){
      actual=admissible(m[2],Number(m[1]));expected=true;
      detail={width:Number(m[1]),coefficients:definitions[m[2]]};
    } else if((m=field.match(/^carry (\w+) (\d+) = (\d+)$/))){
      actual=trace(m[1],Math.max(Number(m[2]),definitions[m[1]].length)).cuts[Number(m[2])];expected=Number(m[3]);
    } else if((m=field.match(/^nextWidth (\w+) (\d+) = (\d+)$/))){
      actual=trace(m[1],Number(m[2])).nextWidth;expected=Number(m[3]);
    } else if((m=field.match(/^\(∀ i, i < (\d+) → nextColumns (\w+) (\d+) i = (\w+) i\)$/))){
      const n=Number(m[1]),t=trace(m[2],Number(m[3]));
      actual=Array.from({length:n},(_,i)=>t.next[i]);expected=Array.from({length:n},(_,i)=>at(m[4],i));detail=t;
    } else if((m=field.match(/^nextColumns (\w+) (\d+) (\d+) = (\d+)$/))){
      actual=trace(m[1],Number(m[2])).next[Number(m[3])];expected=Number(m[4]);
    } else if((m=field.match(/^value (\w+) (\d+)(?: % (\d+))? = (\d+)$/))){
      let v=value(m[1],Number(m[2]));if(m[3])v%=BigInt(m[3]);actual=v.toString();expected=m[4];
    } else if((m=field.match(/^Canonical (\d+) (\w+) (\d+)$/))){
      const n=BigInt(m[1]),name=m[2],w=Number(m[3]);
      detail={positive_width:w>0,digits_bounded:Array.from({length:w},(_,i)=>at(name,i)<=9).every(Boolean),
        leading_digit:at(name,w-1),value:value(name,w).toString()};
      actual=detail.positive_width&&detail.digits_bounded&&detail.leading_digit>0&&value(name,w)===n;expected=true;
    } else if((m=field.match(/^\(∀ i, i < (\d+) → columnSum (\w+) (\d+) i = (\w+) i\)$/))){
      const n=Number(m[1]),w=Number(m[3]);actual=Array.from({length:n},(_,i)=>at(m[2],i)+at(m[2],Math.max(0,w-1-i)));
      expected=Array.from({length:n},(_,i)=>at(m[4],i));
    } else if((m=field.match(/^Lychrel196\.step (\d+) = (\d+)$/))){
      const n=BigInt(m[1]);actual=(n+reverse(n)).toString();expected=m[2];detail={input:m[1],reversed:reverse(n).toString()};
    } else if((m=field.match(/^(\d+) % (\d+) = (\d+)$/))){
      actual=(BigInt(m[1])%BigInt(m[2])).toString();expected=m[3];
    } else if((m=field.match(/^(residual\w+) (\d+) = (\d+)$/))){
      actual=at(m[1],Number(m[2]));expected=Number(m[3]);
    } else throw new Error("unsupported field "+index+": "+field);
    const pass=JSON.stringify(actual)===JSON.stringify(expected);
    resultFields.push({index:index+1,statement:field,actual,expected,pass,detail});
  }
  const rowNames=["residualR","residualH","residualQ","residualA","residualB"];
  const widths=rowNames.map(x=>definitions[x].length);
  const rows=rowNames.map(x=>definitions[x]);
  const traces=rowNames.map((x,i)=>trace(x,widths[i]));
  const values=rowNames.map((x,i)=>value(x,widths[i]).toString());
  const seed=value("residualSeedDigits",definitions.residualSeedDigits.length).toString();
  const sequence=[seed,...values];
  return {definitions,rowNames,widths,rows,traces,values,seed,sequence,
    numericEdges:sequence.slice(0,-1).map((x,i)=>({from:x,reversed:reverse(BigInt(x)).toString(),
      to:sequence[i+1],pass:BigInt(x)+reverse(BigInt(x))===BigInt(sequence[i+1])})),
    numericMod11:sequence.map(x=>Number(BigInt(x)%11n)),numericMod3:sequence.map(x=>Number(BigInt(x)%3n)),
    fieldResults:resultFields,all58:resultFields.length===58&&resultFields.every(x=>x.pass)};
}
