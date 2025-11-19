#@ use mach.asmmini.X86

## Use "I Can't Believe It Can Sort" ( https://arxiv.org/pdf/2110.01111.pdf )
## to sort the bits of an integer (moving 1s in high positions and 0s in
## low positions).

    .text
    .globl  sortbits

## sort the bits of %rdi using ``I can't believe it can sort''
sortbits:
        mov     %rdi, %rax
        mov     $0x8000000, %rdi
loop1:
        #@ assert pop_count(rdi) = 1
        mov     $0x8000000, %rsi
loop2 [@coma:weird]:
        # @ invariant pop_count(rdi) = 1
        #@ invariant pop_count(rsi) = 1
        #@ invariant pop_count(rax) = pop_count(rdi0)
        mov     %rax, %rcx      # if ! (rax & rdi)
        and     %rdi, %rcx
        jnz     cont2
test2:  mov     %rax, %rcx      # && (rax & rsi)
        and     %rsi, %rcx
        jz      cont2
swap:   or      %rdi, %rax      # then swap bits
        andn    %rax, %rsi, %rax
cont2:  shr     $1, %rsi
        jnz     loop2
cont1:  shr     $1, %rdi
        jnz     loop1
        #@ assert pop_count(rax)=pop_count(rdi0)
        ret
