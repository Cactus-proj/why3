#@ use mach.asm.X86

.text

.global f

f:      movq    $0, %rax
.L2:
#@ assert rdi > 0
        addq    %rdi, %rax
#@ assert rax >= rdi
        subq    $1, %rdi
        jne     .L2
        ret

## main:   pushq   %rbx
##         xorq    %rax, %rax
##         popq    %rbx
##         ret

