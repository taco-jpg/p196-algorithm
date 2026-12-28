function run(checkerRaw,inputRaw) {
  const check=new Function(checkerRaw+"\nreturn authorIncomingOneSevenSixteen;")();
  return JSON.stringify(check(JSON.parse(inputRaw)),null,2)+"\n";
}
