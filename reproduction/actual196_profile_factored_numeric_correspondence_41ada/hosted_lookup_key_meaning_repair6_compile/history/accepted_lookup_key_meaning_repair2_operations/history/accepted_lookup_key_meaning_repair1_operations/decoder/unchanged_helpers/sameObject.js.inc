  function sameObject(a,b) {
    const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();
    return JSON.stringify(ak)===JSON.stringify(bk)&&ak.every(k=>JSON.stringify(a[k])===JSON.stringify(b[k]));
  }