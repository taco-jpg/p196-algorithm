  function decode(value) {
    requireValue(typeof value==='string'&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(value),'Canonical base64 shape');
    const out=[];
    for(let i=0;i<value.length;i+=4) {
      const a=alphabet.indexOf(value[i]),b=alphabet.indexOf(value[i+1]);
      const c=value[i+2]==='='?0:alphabet.indexOf(value[i+2]),d=value[i+3]==='='?0:alphabet.indexOf(value[i+3]);
      const n=(a<<18)|(b<<12)|(c<<6)|d;
      out.push((n>>>16)&255);if(value[i+2]!=='=')out.push((n>>>8)&255);if(value[i+3]!=='=')out.push(n&255);
    }
    requireValue(encode(out)===value,'Canonical base64 bits');
    return out;
  }