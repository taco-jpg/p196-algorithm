function recover(previousText, receiptsText) {
  const state = JSON.parse(previousText);
  state.current_checkpoint_version = 151;
  state.latest_v151 = JSON.parse(receiptsText);
  return JSON.stringify(state, null, 2) + "\n";
}
