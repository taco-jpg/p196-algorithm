  function encode(bytes) {
    let s='';
    for(let i=0;i<bytes.length;i+=3) {
      const left=bytes.length-i,n=(bytes[i]<<16)|((bytes[i+1]||0)<<8)|(bytes[i+2]||0);
      s+=alphabet[(n>>>18)&63]+alphabet[(n>>>12)&63]+(left>1?alphabet[(n>>>6)&63]:'=')+(left>2?alphabet[n&63]:'=');
    }
    return s;
  }