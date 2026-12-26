function recover(previousText, receiptsText) {
  const state = JSON.parse(previousText);
  state.current_checkpoint_version = 148;
  state.latest_v148 = JSON.parse(receiptsText);
  return JSON.stringify(state, null, 2) + "\n";
}
