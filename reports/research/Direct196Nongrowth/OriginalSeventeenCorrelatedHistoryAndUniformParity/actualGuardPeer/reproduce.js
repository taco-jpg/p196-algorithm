function reproduce(get) {
  const input=JSON.parse(get("5853006b94728acf5c42e59694d73037b8909c15"));
  const review=new Function(get("159fd572d2dfdeecbedfcb0ace2d2251787ab7a6")+";return review;")();
  return JSON.stringify(review(input),null,2)+"\n";
}
