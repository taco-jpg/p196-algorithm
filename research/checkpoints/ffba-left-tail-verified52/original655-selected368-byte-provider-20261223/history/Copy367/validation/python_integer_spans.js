function pythonIntegerSpans(source){
 const spans=[];let i=0,line=1;
 const step=n=>{for(let k=0;k<n;k++)if(source[i+k]==="\n")line++;i+=n;};
 while(i<source.length){
  const c=source[i];
  if(c==="#"){while(i<source.length&&source[i]!=="\n")step(1);continue;}
  if(c==="'"||c==='"'){const quote=source.slice(i,i+3)===c.repeat(3)?c.repeat(3):c;step(quote.length);while(i<source.length){if(source[i]==="\\"){step(Math.min(2,source.length-i));continue;}if(source.slice(i,i+quote.length)===quote){step(quote.length);break;}step(1);}continue;}
  if(/[0-9]/.test(c)&&!(i>0&&/[A-Za-z0-9_]/.test(source[i-1]))){const m=/^(?:0[xX][0-9A-Fa-f]+|0[oO][0-7]+|0[bB][01]+|[0-9][0-9_]*)/.exec(source.slice(i));if(m){spans.push({offset:i,line,token:m[0]});step(m[0].length);continue;}}
  step(1);
 }return spans;
}
